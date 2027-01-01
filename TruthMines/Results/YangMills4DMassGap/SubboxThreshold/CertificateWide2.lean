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
  (hSeed:subboxRatio N d hb 4 ![8,8,8]≤(1058414148277/1000000000000:ℝ))

include hSeed
private theorem n93277 : subboxTail N d hb 4 ![8,8,8]≤(1169281277/40000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,8] (t:=4) (P:=(1058414148277/1000000000000:ℝ)) (E:=(1169281277/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n93278 : subboxTail N d hb 5 ![8,8,8]≤(12087145651/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,8] (s:=4) (t:=5) (Y:=(1169281277/40000000000:ℝ)) (B:=(12087145651/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n93277 N d hb hSeed) (by norm_num)

private theorem n93279 : subboxRatio N d hb 5 ![8,8,8]≤(128040048799/125000000000:ℝ) :=
  ratio_from_tail N d hb ![8,8,8] (t:=5) (Y:=(12087145651/1000000000000:ℝ)) (P:=(128040048799/125000000000:ℝ)) (n93278 N d hb hSeed) (by norm_num)

private theorem n93362 : subboxTail N d hb 8 ![8,8,8]≤(854511691/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,8] (s:=4) (t:=8) (Y:=(1169281277/40000000000:ℝ)) (B:=(854511691/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n93277 N d hb hSeed) (by norm_num)

private theorem n93363 : subboxRatio N d hb 4 ![8,8,10]≤(8596264629/8000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![4,8,8]) (c₂:=![8,8,8])
    (A:=(1058414148277/1000000000000:ℝ)) (P:=(8596264629/8000000000:ℝ)) (Y:=(854511691/1000000000000:ℝ)) (E:=(1169281277/40000000000:ℝ)) (C:=(85486887801/500000000000:ℝ)) (L:=(14609909/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hSeed) (n93362 N d hb hSeed) (n93277 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n93364 : subboxTail N d hb 4 ![8,8,10]≤(2332402447/62500000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=4) (P:=(8596264629/8000000000:ℝ)) (E:=(2332402447/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n93363 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n93367 : subboxTail N d hb 8 ![8,8,10]≤(1392665901/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=4) (t:=8) (Y:=(2332402447/62500000000:ℝ)) (B:=(1392665901/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n93364 N d hb hSeed) (by norm_num)

private theorem n93368 : subboxRatio N d hb 5 ![8,8,10]≤(258002232779/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(128040048799/125000000000:ℝ)) (P:=(258002232779/250000000000:ℝ)) (Y:=(1392665901/1000000000000:ℝ)) (E:=(2332402447/62500000000:ℝ)) (C:=(193179810433/1000000000000:ℝ)) (L:=(134517467/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93279 N d hb hSeed) (n93367 N d hb hSeed) (n93364 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n93370 : subboxTail N d hb 5 ![8,8,10]≤(1600856709/100000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(258002232779/250000000000:ℝ)) (E:=(1600856709/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n93368 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n93548 : subboxTail N d hb 8 ![8,8,10]≤(1339565447/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(1600856709/100000000000:ℝ)) (B:=(1339565447/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n93370 N d hb hSeed) (by norm_num)

private theorem n93549 : subboxRatio N d hb 4 ![8,10,10]≤(1095570105529/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![4,8,10]) (c₂:=![8,8,10])
    (A:=(8596264629/8000000000:ℝ)) (P:=(1095570105529/1000000000000:ℝ)) (Y:=(1339565447/1000000000000:ℝ)) (E:=(1600856709/100000000000:ℝ)) (C:=(191311459191/1000000000000:ℝ)) (L:=(12813711/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93363 N d hb hSeed) (n93548 N d hb hSeed) (n93370 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n93551 : subboxTail N d hb 4 ![8,10,10]≤(9578933371/200000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=4) (P:=(1095570105529/1000000000000:ℝ)) (E:=(9578933371/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n93549 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n93554 : subboxTail N d hb 8 ![8,10,10]≤(1146949557/500000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=4) (t:=8) (Y:=(9578933371/200000000000:ℝ)) (B:=(1146949557/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n93551 N d hb hSeed) (by norm_num)

private theorem n93555 : subboxRatio N d hb 5 ![8,10,10]≤(208525996687/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(258002232779/250000000000:ℝ)) (P:=(208525996687/200000000000:ℝ)) (Y:=(1146949557/500000000000:ℝ)) (E:=(9578933371/200000000000:ℝ)) (C:=(218848502103/1000000000000:ℝ)) (L:=(100403277/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93368 N d hb hSeed) (n93554 N d hb hSeed) (n93551 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n93558 : subboxTail N d hb 5 ![8,10,10]≤(83299549/3906250000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(208525996687/200000000000:ℝ)) (E:=(83299549/3906250000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n93555 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n93755 : subboxTail N d hb 8 ![8,10,10]≤(2119396363/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(83299549/3906250000:ℝ)) (B:=(2119396363/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n93558 N d hb hSeed) (by norm_num)

private theorem n93756 : subboxRatio N d hb 5 ![8,10,12]≤(262906922949/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=12)
    (a:=![8,8,10]) (b:=![8,10,12]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(258002232779/250000000000:ℝ)) (P:=(262906922949/250000000000:ℝ)) (Y:=(2119396363/1000000000000:ℝ)) (E:=(83299549/3906250000:ℝ)) (C:=(230184511/5000000000:ℝ)) (L:=(97570443/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93368 N d hb hSeed) (n93755 N d hb hSeed) (n93558 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n93846 : subboxRatio N d hb 4 ![10,10,10]≤(1123316413403/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![4,10,10]) (c₂:=![8,10,10])
    (A:=(1095570105529/1000000000000:ℝ)) (P:=(1123316413403/1000000000000:ℝ)) (Y:=(2119396363/1000000000000:ℝ)) (E:=(83299549/3906250000:ℝ)) (C:=(42912423469/200000000000:ℝ)) (L:=(454742171/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93549 N d hb hSeed) (n93755 N d hb hSeed) (n93558 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n93849 : subboxTail N d hb 4 ![10,10,10]≤(15473603567/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=4) (P:=(1123316413403/1000000000000:ℝ)) (E:=(15473603567/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n93846 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n93852 : subboxTail N d hb 8 ![10,10,10]≤(1915459259/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=4) (t:=8) (Y:=(15473603567/250000000000:ℝ)) (B:=(1915459259/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n93849 N d hb hSeed) (by norm_num)

private theorem n93853 : subboxRatio N d hb 5 ![10,10,10]≤(528804031307/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(208525996687/200000000000:ℝ)) (P:=(528804031307/500000000000:ℝ)) (Y:=(1915459259/500000000000:ℝ)) (E:=(15473603567/250000000000:ℝ)) (C:=(248785880377/1000000000000:ℝ)) (L:=(238269609/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93555 N d hb hSeed) (n93852 N d hb hSeed) (n93849 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n93857 : subboxTail N d hb 5 ![10,10,10]≤(28827968949/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(528804031307/500000000000:ℝ)) (E:=(28827968949/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n93853 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n93858 : subboxTail N d hb 6 ![10,10,10]≤(14183285817/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(28827968949/1000000000000:ℝ)) (B:=(14183285817/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n93857 N d hb hSeed) (by norm_num)

private theorem n93859 : subboxRatio N d hb 6 ![10,10,10]≤(1028567737231/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(14183285817/1000000000000:ℝ)) (P:=(1028567737231/1000000000000:ℝ)) (n93858 N d hb hSeed) (by norm_num)

private theorem n94280 : subboxTail N d hb 8 ![10,10,10]≤(1716613317/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(28827968949/1000000000000:ℝ)) (B:=(1716613317/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n93857 N d hb hSeed) (by norm_num)

private theorem n94281 : subboxRatio N d hb 5 ![10,10,12]≤(1069893810887/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=12)
    (a:=![8,10,10]) (b:=![10,10,12]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(208525996687/200000000000:ℝ)) (P:=(1069893810887/1000000000000:ℝ)) (Y:=(1716613317/500000000000:ℝ)) (E:=(28827968949/1000000000000:ℝ)) (C:=(58593742281/1000000000000:ℝ)) (L:=(50291399/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93555 N d hb hSeed) (n94280 N d hb hSeed) (n93857 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n94284 : subboxTail N d hb 5 ![10,10,12]≤(17494845093/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=5) (P:=(1069893810887/1000000000000:ℝ)) (E:=(17494845093/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n94281 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n94288 : subboxTail N d hb 10 ![10,10,12]≤(61213921/50000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=5) (t:=10) (Y:=(17494845093/500000000000:ℝ)) (B:=(61213921/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n94284 N d hb hSeed) (by norm_num)

private theorem n94289 : subboxRatio N d hb 6 ![10,10,12]≤(258891673377/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1028567737231/1000000000000:ℝ)) (P:=(258891673377/250000000000:ℝ)) (Y:=(61213921/50000000000:ℝ)) (E:=(17494845093/500000000000:ℝ)) (C:=(261562836821/1000000000000:ℝ)) (L:=(40028217/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93859 N d hb hSeed) (n94288 N d hb hSeed) (n94284 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n94291 : subboxTail N d hb 6 ![10,10,12]≤(4447243563/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(258891673377/250000000000:ℝ)) (E:=(4447243563/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n94289 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n94731 : subboxTail N d hb 8 ![10,10,12]≤(4643739781/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=8) (Y:=(4447243563/250000000000:ℝ)) (B:=(4643739781/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n94291 N d hb hSeed) (by norm_num)

private theorem n94732 : subboxRatio N d hb 5 ![10,12,12]≤(135701218463/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=8) (v:=12)
    (a:=![8,10,12]) (b:=![10,12,12]) (c₁:=![5,10,12]) (c₂:=![10,10,12])
    (A:=(262906922949/250000000000:ℝ)) (P:=(135701218463/125000000000:ℝ)) (Y:=(4643739781/1000000000000:ℝ)) (E:=(4447243563/250000000000:ℝ)) (C:=(17036247721/250000000000:ℝ)) (L:=(63289521/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93756 N d hb hSeed) (n94731 N d hb hSeed) (n94291 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n94737 : subboxTail N d hb 5 ![10,12,12]≤(42883592121/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=5) (P:=(135701218463/125000000000:ℝ)) (E:=(42883592121/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n94732 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n94741 : subboxTail N d hb 10 ![10,12,12]≤(919501237/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=5) (t:=10) (Y:=(42883592121/1000000000000:ℝ)) (B:=(919501237/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n94737 N d hb hSeed) (by norm_num)

private theorem n94742 : subboxRatio N d hb 6 ![10,12,12]≤(652866937/625000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(258891673377/250000000000:ℝ)) (P:=(652866937/625000000:ℝ)) (Y:=(919501237/500000000000:ℝ)) (E:=(42883592121/1000000000000:ℝ)) (C:=(283737320251/1000000000000:ℝ)) (L:=(521793633/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n94289 N d hb hSeed) (n94741 N d hb hSeed) (n94737 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n94746 : subboxTail N d hb 6 ![10,12,12]≤(11152320287/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(652866937/625000000:ℝ)) (E:=(11152320287/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n94742 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n95327 : subboxTail N d hb 10 ![10,12,12]≤(441840367/250000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(11152320287/500000000000:ℝ)) (B:=(441840367/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n94746 N d hb hSeed) (by norm_num)

private theorem n95328 : subboxRatio N d hb 5 ![12,12,12]≤(1105382864709/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![5,12,12]) (c₂:=![10,12,12])
    (A:=(135701218463/125000000000:ℝ)) (P:=(1105382864709/1000000000000:ℝ)) (Y:=(441840367/250000000000:ℝ)) (E:=(11152320287/500000000000:ℝ)) (C:=(281491364677/1000000000000:ℝ)) (L:=(497496991/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n94732 N d hb hSeed) (n95327 N d hb hSeed) (n94746 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n95334 : subboxTail N d hb 5 ![12,12,12]≤(52838542173/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=5) (P:=(1105382864709/1000000000000:ℝ)) (E:=(52838542173/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n95328 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n95339 : subboxTail N d hb 10 ![12,12,12]≤(2791911539/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=5) (t:=10) (Y:=(52838542173/1000000000000:ℝ)) (B:=(2791911539/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n95334 N d hb hSeed) (by norm_num)

private theorem n95340 : subboxRatio N d hb 6 ![12,12,12]≤(1056361931047/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(652866937/625000000:ℝ)) (P:=(1056361931047/1000000000000:ℝ)) (Y:=(2791911539/1000000000000:ℝ)) (E:=(52838542173/1000000000000:ℝ)) (C:=(308446843853/1000000000000:ℝ)) (L:=(430578151/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n94742 N d hb hSeed) (n95339 N d hb hSeed) (n95334 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n95346 : subboxTail N d hb 6 ![12,12,12]≤(2820338153/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1056361931047/1000000000000:ℝ)) (E:=(2820338153/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n95340 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n95347 : subboxTail N d hb 7 ![12,12,12]≤(15560302881/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(2820338153/100000000000:ℝ)) (B:=(15560302881/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n95346 N d hb hSeed) (by norm_num)

private theorem n95348 : subboxRatio N d hb 7 ![12,12,12]≤(257840682197/250000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(15560302881/1000000000000:ℝ)) (P:=(257840682197/250000000000:ℝ)) (n95347 N d hb hSeed) (by norm_num)

private theorem n95848 : subboxTail N d hb 10 ![12,12,12]≤(130658793/50000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(2820338153/100000000000:ℝ)) (B:=(130658793/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n95346 N d hb hSeed) (by norm_num)

private theorem n95849 : subboxRatio N d hb 6 ![12,12,14]≤(42664252711/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,12,12]) (b:=![12,12,14]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(652866937/625000000:ℝ)) (P:=(42664252711/40000000000:ℝ)) (Y:=(130658793/50000000000:ℝ)) (E:=(2820338153/100000000000:ℝ)) (C:=(9265470019/100000000000:ℝ)) (L:=(9684921/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n94742 N d hb hSeed) (n95848 N d hb hSeed) (n95346 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n95852 : subboxTail N d hb 6 ![12,12,14]≤(6668035519/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=6) (P:=(42664252711/40000000000:ℝ)) (E:=(6668035519/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n95849 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n95858 : subboxTail N d hb 12 ![12,12,14]≤(1111567443/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=6) (t:=12) (Y:=(6668035519/200000000000:ℝ)) (B:=(1111567443/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n95852 N d hb hSeed) (by norm_num)

private theorem n95859 : subboxRatio N d hb 7 ![12,12,14]≤(259414488271/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(257840682197/250000000000:ℝ)) (P:=(259414488271/250000000000:ℝ)) (Y:=(1111567443/1000000000000:ℝ)) (E:=(6668035519/200000000000:ℝ)) (C:=(12874072813/40000000000:ℝ)) (L:=(89440001/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n95348 N d hb hSeed) (n95858 N d hb hSeed) (n95852 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n95861 : subboxTail N d hb 7 ![12,12,14]≤(4708914181/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=7) (P:=(259414488271/250000000000:ℝ)) (E:=(4708914181/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n95859 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n96379 : subboxTail N d hb 12 ![12,12,14]≤(551815857/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=7) (t:=12) (Y:=(4708914181/250000000000:ℝ)) (B:=(551815857/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n95861 N d hb hSeed) (by norm_num)

private theorem n96380 : subboxRatio N d hb 6 ![12,14,14]≤(269784095289/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![6,12,14]) (c₂:=![12,12,14])
    (A:=(42664252711/40000000000:ℝ)) (P:=(269784095289/250000000000:ℝ)) (Y:=(551815857/500000000000:ℝ)) (E:=(4708914181/250000000000:ℝ)) (C:=(321467714061/1000000000000:ℝ)) (L:=(88695491/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n95849 N d hb hSeed) (n96379 N d hb hSeed) (n95861 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n96385 : subboxTail N d hb 6 ![12,14,14]≤(9907583733/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=6) (P:=(269784095289/250000000000:ℝ)) (E:=(9907583733/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n96380 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n96391 : subboxTail N d hb 12 ![12,14,14]≤(1570563447/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=6) (t:=12) (Y:=(9907583733/250000000000:ℝ)) (B:=(1570563447/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n96385 N d hb hSeed) (by norm_num)

private theorem n96392 : subboxRatio N d hb 7 ![12,14,14]≤(261356067829/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(259414488271/250000000000:ℝ)) (P:=(261356067829/250000000000:ℝ)) (Y:=(1570563447/1000000000000:ℝ)) (E:=(9907583733/250000000000:ℝ)) (C:=(340938396513/1000000000000:ℝ)) (L:=(535465383/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n95859 N d hb hSeed) (n96391 N d hb hSeed) (n96385 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n96397 : subboxTail N d hb 7 ![12,14,14]≤(11361931807/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(261356067829/250000000000:ℝ)) (E:=(11361931807/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n96392 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n96407 : subboxTail N d hb 11 ![12,14,14]≤(522828347/200000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=11) (Y:=(11361931807/500000000000:ℝ)) (B:=(522828347/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n96397 N d hb hSeed) (by norm_num)

private theorem n96790 : subboxTail N d hb 12 ![12,14,14]≤(761221199/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(11361931807/500000000000:ℝ)) (B:=(761221199/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n96397 N d hb hSeed) (by norm_num)

private theorem n96791 : subboxRatio N d hb 6 ![14,14,14]≤(547149063547/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=11) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![6,14,14]) (c₂:=![12,14,14])
    (A:=(269784095289/250000000000:ℝ)) (P:=(547149063547/500000000000:ℝ)) (Y:=(761221199/500000000000:ℝ)) (E:=(522828347/200000000000:ℝ)) (C:=(169587361323/500000000000:ℝ)) (L:=(258186989/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n96380 N d hb hSeed) (n96790 N d hb hSeed) (n96407 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n96799 : subboxTail N d hb 6 ![14,14,14]≤(1476698317/31250000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=6) (P:=(547149063547/500000000000:ℝ)) (E:=(1476698317/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n96791 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n96805 : subboxTail N d hb 12 ![14,14,14]≤(223297323/100000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=6) (t:=12) (Y:=(1476698317/31250000000:ℝ)) (B:=(223297323/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n96799 N d hb hSeed) (by norm_num)

private theorem n96806 : subboxRatio N d hb 7 ![14,14,14]≤(1055085566803/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(261356067829/250000000000:ℝ)) (P:=(1055085566803/1000000000000:ℝ)) (Y:=(223297323/100000000000:ℝ)) (E:=(1476698317/31250000000:ℝ)) (C:=(72306484757/200000000000:ℝ)) (L:=(12613941/15625000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n96392 N d hb hSeed) (n96805 N d hb hSeed) (n96799 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n96814 : subboxTail N d hb 7 ![14,14,14]≤(13781854627/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1055085566803/1000000000000:ℝ)) (E:=(13781854627/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n96806 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n97545 : subboxRatio N d hb 5 ![8,8,10]≤(1031953691581/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(128040048799/125000000000:ℝ)) (P:=(1031953691581/1000000000000:ℝ)) (Y:=(1339565447/1000000000000:ℝ)) (E:=(1600856709/100000000000:ℝ)) (C:=(191311459191/1000000000000:ℝ)) (L:=(12813711/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93279 N d hb hSeed) (n93548 N d hb hSeed) (n93370 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n97547 : subboxTail N d hb 5 ![8,8,10]≤(7990463059/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1031953691581/1000000000000:ℝ)) (E:=(7990463059/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n97545 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n97723 : subboxRatio N d hb 5 ![8,10,10]≤(521191295157/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1031953691581/1000000000000:ℝ)) (P:=(521191295157/500000000000:ℝ)) (Y:=(2119396363/1000000000000:ℝ)) (E:=(83299549/3906250000:ℝ)) (C:=(42912423469/200000000000:ℝ)) (L:=(454742171/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n97545 N d hb hSeed) (n93755 N d hb hSeed) (n93558 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n97726 : subboxTail N d hb 5 ![8,10,10]≤(2120082011/100000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(521191295157/500000000000:ℝ)) (E:=(2120082011/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n97723 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n98021 : subboxRatio N d hb 5 ![10,10,10]≤(528449835097/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(521191295157/500000000000:ℝ)) (P:=(528449835097/500000000000:ℝ)) (Y:=(1716613317/500000000000:ℝ)) (E:=(28827968949/1000000000000:ℝ)) (C:=(121030721597/500000000000:ℝ)) (L:=(831051793/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n97723 N d hb hSeed) (n94280 N d hb hSeed) (n93857 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n98025 : subboxTail N d hb 5 ![10,10,10]≤(569457991/20000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(528449835097/500000000000:ℝ)) (E:=(569457991/20000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n98021 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n98026 : subboxTail N d hb 6 ![10,10,10]≤(3493478251/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(569457991/20000000000:ℝ)) (B:=(3493478251/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n98025 N d hb hSeed) (by norm_num)

private theorem n98027 : subboxRatio N d hb 6 ![10,10,10]≤(1028143096253/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(3493478251/250000000000:ℝ)) (P:=(1028143096253/1000000000000:ℝ)) (n98026 N d hb hSeed) (by norm_num)

private theorem n98436 : subboxTail N d hb 8 ![10,10,10]≤(1682909329/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(569457991/20000000000:ℝ)) (B:=(1682909329/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n98025 N d hb hSeed) (by norm_num)

private theorem n98437 : subboxRatio N d hb 5 ![10,10,12]≤(1069411574673/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=12)
    (a:=![8,10,10]) (b:=![10,10,12]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(521191295157/500000000000:ℝ)) (P:=(1069411574673/1000000000000:ℝ)) (Y:=(1682909329/500000000000:ℝ)) (E:=(569457991/20000000000:ℝ)) (C:=(5801567597/100000000000:ℝ)) (L:=(48817561/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n97723 N d hb hSeed) (n98436 N d hb hSeed) (n98025 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n98440 : subboxTail N d hb 5 ![10,10,12]≤(1389907647/40000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=5) (P:=(1069411574673/1000000000000:ℝ)) (E:=(1389907647/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n98437 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n98445 : subboxTail N d hb 10 ![10,10,12]≤(603701021/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=5) (t:=10) (Y:=(1389907647/40000000000:ℝ)) (B:=(603701021/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n98440 N d hb hSeed) (by norm_num)

private theorem n98446 : subboxRatio N d hb 6 ![10,10,12]≤(1035038215581/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1028143096253/1000000000000:ℝ)) (P:=(1035038215581/1000000000000:ℝ)) (Y:=(603701021/500000000000:ℝ)) (E:=(1389907647/40000000000:ℝ)) (C:=(260837711501/1000000000000:ℝ)) (L:=(62987197/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n98027 N d hb hSeed) (n98445 N d hb hSeed) (n98440 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n98448 : subboxTail N d hb 6 ![10,10,12]≤(4381122011/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(1035038215581/1000000000000:ℝ)) (E:=(4381122011/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n98446 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n98884 : subboxRatio N d hb 6 ![10,12,12]≤(521941600993/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1035038215581/1000000000000:ℝ)) (P:=(521941600993/500000000000:ℝ)) (Y:=(441840367/250000000000:ℝ)) (E:=(11152320287/500000000000:ℝ)) (C:=(281491364677/1000000000000:ℝ)) (L:=(497496991/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n98446 N d hb hSeed) (n95327 N d hb hSeed) (n94746 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n98888 : subboxTail N d hb 6 ![10,12,12]≤(10976087303/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(521941600993/500000000000:ℝ)) (E:=(10976087303/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n98884 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n99448 : subboxRatio N d hb 6 ![12,12,12]≤(527675670247/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(521941600993/500000000000:ℝ)) (P:=(527675670247/500000000000:ℝ)) (Y:=(130658793/50000000000:ℝ)) (E:=(2820338153/100000000000:ℝ)) (C:=(152196172907/500000000000:ℝ)) (L:=(79543073/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n98884 N d hb hSeed) (n95848 N d hb hSeed) (n95346 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n99454 : subboxTail N d hb 6 ![12,12,12]≤(27696900761/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(527675670247/500000000000:ℝ)) (E:=(27696900761/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n99448 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n99455 : subboxTail N d hb 7 ![12,12,12]≤(7617393221/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(27696900761/1000000000000:ℝ)) (B:=(7617393221/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n99454 N d hb hSeed) (by norm_num)

private theorem n99456 : subboxRatio N d hb 7 ![12,12,12]≤(515350835801/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(7617393221/500000000000:ℝ)) (P:=(515350835801/500000000000:ℝ)) (n99455 N d hb hSeed) (by norm_num)

private theorem n99464 : subboxTail N d hb 8 ![12,12,12]≤(4189976343/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(27696900761/1000000000000:ℝ)) (B:=(4189976343/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n99454 N d hb hSeed) (by norm_num)

private theorem n99465 : subboxRatio N d hb 8 ![12,12,12]≤(50841506449/50000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(4189976343/500000000000:ℝ)) (P:=(50841506449/50000000000:ℝ)) (n99464 N d hb hSeed) (by norm_num)

private theorem n99919 : subboxTail N d hb 10 ![12,12,12]≤(2535431947/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(27696900761/1000000000000:ℝ)) (B:=(2535431947/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n99454 N d hb hSeed) (by norm_num)

private theorem n99920 : subboxRatio N d hb 6 ![12,12,14]≤(8523961803/8000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,12,12]) (b:=![12,12,14]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(521941600993/500000000000:ℝ)) (P:=(8523961803/8000000000:ℝ)) (Y:=(2535431947/1000000000000:ℝ)) (E:=(27696900761/1000000000000:ℝ)) (C:=(91542081509/1000000000000:ℝ)) (L:=(232098717/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n98884 N d hb hSeed) (n99919 N d hb hSeed) (n99454 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n99923 : subboxTail N d hb 6 ![12,12,14]≤(16391403477/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=6) (P:=(8523961803/8000000000:ℝ)) (E:=(16391403477/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n99920 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n99933 : subboxTail N d hb 12 ![12,12,14]≤(67169527/62500000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=6) (t:=12) (Y:=(16391403477/500000000000:ℝ)) (B:=(67169527/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n99923 N d hb hSeed) (by norm_num)

private theorem n99934 : subboxRatio N d hb 7 ![12,12,14]≤(1036851823673/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(515350835801/500000000000:ℝ)) (P:=(1036851823673/1000000000000:ℝ)) (Y:=(67169527/62500000000:ℝ)) (E:=(16391403477/500000000000:ℝ)) (C:=(80012048121/250000000000:ℝ)) (L:=(343959771/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n99456 N d hb hSeed) (n99933 N d hb hSeed) (n99923 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n99936 : subboxTail N d hb 7 ![12,12,14]≤(4608042987/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=7) (P:=(1036851823673/1000000000000:ℝ)) (E:=(4608042987/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n99934 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n100298 : subboxTail N d hb 12 ![12,12,14]≤(53170727/50000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=7) (t:=12) (Y:=(4608042987/250000000000:ℝ)) (B:=(53170727/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n99936 N d hb hSeed) (by norm_num)

private theorem n100299 : subboxRatio N d hb 7 ![12,12,16]≤(1042506943393/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(515350835801/500000000000:ℝ)) (P:=(1042506943393/1000000000000:ℝ)) (Y:=(53170727/50000000000:ℝ)) (E:=(4608042987/250000000000:ℝ)) (C:=(25517661579/250000000000:ℝ)) (L:=(108543409/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n99456 N d hb hSeed) (n100298 N d hb hSeed) (n99936 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n100302 : subboxTail N d hb 7 ![12,12,16]≤(21263080787/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=7) (P:=(1042506943393/1000000000000:ℝ)) (E:=(21263080787/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n100299 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n100309 : subboxTail N d hb 12 ![12,12,16]≤(271708649/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=7) (t:=12) (Y:=(21263080787/1000000000000:ℝ)) (B:=(271708649/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n100302 N d hb hSeed) (by norm_num)

private theorem n100310 : subboxRatio N d hb 8 ![12,12,16]≤(1024201350151/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(50841506449/50000000000:ℝ)) (P:=(1024201350151/1000000000000:ℝ)) (Y:=(271708649/200000000000:ℝ)) (E:=(21263080787/1000000000000:ℝ)) (C:=(1384419907/12500000000:ℝ)) (L:=(30092709/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n99465 N d hb hSeed) (n100309 N d hb hSeed) (n100302 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n100313 : subboxTail N d hb 8 ![12,12,16]≤(12102447453/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1024201350151/1000000000000:ℝ)) (E:=(12102447453/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n100310 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n100414 : subboxRatio N d hb 6 ![12,14,14]≤(215558135557/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![6,12,14]) (c₂:=![12,12,14])
    (A:=(8523961803/8000000000:ℝ)) (P:=(215558135557/200000000000:ℝ)) (Y:=(53170727/50000000000:ℝ)) (E:=(4608042987/250000000000:ℝ)) (C:=(319484970407/1000000000000:ℝ)) (L:=(169872481/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n99920 N d hb hSeed) (n100298 N d hb hSeed) (n99936 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n100419 : subboxTail N d hb 6 ![12,14,14]≤(38954360321/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=6) (P:=(215558135557/200000000000:ℝ)) (E:=(38954360321/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n100414 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n100426 : subboxTail N d hb 12 ![12,14,14]≤(1517442189/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=6) (t:=12) (Y:=(38954360321/1000000000000:ℝ)) (B:=(1517442189/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n100419 N d hb hSeed) (by norm_num)

private theorem n100427 : subboxRatio N d hb 7 ![12,14,14]≤(522217086887/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1036851823673/1000000000000:ℝ)) (P:=(522217086887/500000000000:ℝ)) (Y:=(1517442189/1000000000000:ℝ)) (E:=(38954360321/1000000000000:ℝ)) (C:=(338988807439/1000000000000:ℝ)) (L:=(257197959/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n99934 N d hb hSeed) (n100426 N d hb hSeed) (n100419 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n100432 : subboxTail N d hb 7 ![12,14,14]≤(11114032029/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(522217086887/500000000000:ℝ)) (E:=(11114032029/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n100427 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n100813 : subboxTail N d hb 12 ![14,14,14]≤(211979143/100000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(13781854627/500000000000:ℝ)) (B:=(211979143/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n96814 N d hb hSeed) (by norm_num)

private theorem n100814 : subboxRatio N d hb 7 ![14,14,14]≤(263457767167/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(522217086887/500000000000:ℝ)) (P:=(263457767167/250000000000:ℝ)) (Y:=(211979143/100000000000:ℝ)) (E:=(13781854627/500000000000:ℝ)) (C:=(89602927139/250000000000:ℝ)) (L:=(189939517/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n100427 N d hb hSeed) (n100813 N d hb hSeed) (n96814 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n100822 : subboxTail N d hb 7 ![14,14,14]≤(1683441343/62500000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(263457767167/250000000000:ℝ)) (E:=(1683441343/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n100814 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n100823 : subboxTail N d hb 8 ![14,14,14]≤(3214457419/200000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(1683441343/62500000000:ℝ)) (B:=(3214457419/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n100822 N d hb hSeed) (by norm_num)

private theorem n100824 : subboxRatio N d hb 8 ![14,14,14]≤(1032402892603/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(3214457419/200000000000:ℝ)) (P:=(1032402892603/1000000000000:ℝ)) (n100823 N d hb hSeed) (by norm_num)

private theorem n101083 : subboxTail N d hb 12 ![14,14,14]≤(407517739/200000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(1683441343/62500000000:ℝ)) (B:=(407517739/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n100822 N d hb hSeed) (by norm_num)

private theorem n101084 : subboxRatio N d hb 7 ![14,14,16]≤(531142778891/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(522217086887/500000000000:ℝ)) (P:=(531142778891/500000000000:ℝ)) (Y:=(407517739/200000000000:ℝ)) (E:=(1683441343/62500000000:ℝ)) (C:=(25355304853/200000000000:ℝ)) (L:=(64579603/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n100427 N d hb hSeed) (n101083 N d hb hSeed) (n100822 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n101087 : subboxTail N d hb 7 ![14,14,16]≤(31173042153/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(531142778891/500000000000:ℝ)) (E:=(31173042153/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n101084 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n101099 : subboxTail N d hb 14 ![14,14,16]≤(485879279/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=14) (Y:=(31173042153/1000000000000:ℝ)) (B:=(485879279/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n101087 N d hb hSeed) (by norm_num)

private theorem n101100 : subboxRatio N d hb 8 ![14,14,16]≤(1037894264699/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1032402892603/1000000000000:ℝ)) (P:=(1037894264699/1000000000000:ℝ)) (Y:=(485879279/500000000000:ℝ)) (E:=(31173042153/1000000000000:ℝ)) (C:=(371236950343/1000000000000:ℝ)) (L:=(360752683/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n100824 N d hb hSeed) (n101099 N d hb hSeed) (n101087 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n101102 : subboxTail N d hb 8 ![14,14,16]≤(9476969571/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1037894264699/1000000000000:ℝ)) (E:=(9476969571/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n101100 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n101221 : subboxTail N d hb 14 ![14,14,16]≤(484110049/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(9476969571/500000000000:ℝ)) (B:=(484110049/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n101102 N d hb hSeed) (by norm_num)

private theorem n101222 : subboxRatio N d hb 7 ![14,16,16]≤(1072295216091/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![7,14,16]) (c₂:=![14,14,16])
    (A:=(531142778891/500000000000:ℝ)) (P:=(1072295216091/1000000000000:ℝ)) (Y:=(484110049/500000000000:ℝ)) (E:=(9476969571/500000000000:ℝ)) (C:=(371043536353/1000000000000:ℝ)) (L:=(359251809/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n101084 N d hb hSeed) (n101221 N d hb hSeed) (n101102 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n101227 : subboxTail N d hb 7 ![14,16,16]≤(36194964139/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=7) (P:=(1072295216091/1000000000000:ℝ)) (E:=(36194964139/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n101222 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n101237 : subboxTail N d hb 14 ![14,16,16]≤(131007543/100000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=7) (t:=14) (Y:=(36194964139/1000000000000:ℝ)) (B:=(131007543/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n101227 N d hb hSeed) (by norm_num)

private theorem n101238 : subboxRatio N d hb 8 ![14,16,16]≤(208891195963/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1037894264699/1000000000000:ℝ)) (P:=(208891195963/200000000000:ℝ)) (Y:=(131007543/100000000000:ℝ)) (E:=(36194964139/1000000000000:ℝ)) (C:=(387422809319/1000000000000:ℝ)) (L:=(507553103/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n101100 N d hb hSeed) (n101237 N d hb hSeed) (n101227 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n101244 : subboxTail N d hb 8 ![14,16,16]≤(11119491629/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(208891195963/200000000000:ℝ)) (E:=(11119491629/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n101238 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n101360 : subboxTail N d hb 14 ![14,16,16]≤(640355477/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(11119491629/500000000000:ℝ)) (B:=(640355477/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n101244 N d hb hSeed) (by norm_num)

private theorem n101361 : subboxRatio N d hb 7 ![16,16,16]≤(542045217343/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![7,16,16]) (c₂:=![14,16,16])
    (A:=(1072295216091/1000000000000:ℝ)) (P:=(542045217343/500000000000:ℝ)) (Y:=(640355477/500000000000:ℝ)) (E:=(11119491629/500000000000:ℝ)) (C:=(386170177757/1000000000000:ℝ)) (L:=(61821547/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n101222 N d hb hSeed) (n101360 N d hb hSeed) (n101244 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n101369 : subboxTail N d hb 7 ![16,16,16]≤(42119808851/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=7) (P:=(542045217343/500000000000:ℝ)) (E:=(42119808851/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n101361 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n101375 : subboxTail N d hb 14 ![16,16,16]≤(887039149/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=7) (t:=14) (Y:=(42119808851/1000000000000:ℝ)) (B:=(887039149/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n101369 N d hb hSeed) (by norm_num)

private theorem n101376 : subboxRatio N d hb 8 ![16,16,16]≤(131542746413/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(208891195963/200000000000:ℝ)) (P:=(131542746413/125000000000:ℝ)) (Y:=(887039149/500000000000:ℝ)) (E:=(42119808851/1000000000000:ℝ)) (C:=(404572269683/1000000000000:ℝ)) (L:=(717742883/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n101238 N d hb hSeed) (n101375 N d hb hSeed) (n101369 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n101386 : subboxTail N d hb 8 ![16,16,16]≤(26188935293/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(131542746413/125000000000:ℝ)) (E:=(26188935293/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n101376 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n101519 : subboxTail N d hb 8 ![8,8,10]≤(1335866657/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(7990463059/500000000000:ℝ)) (B:=(1335866657/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n97547 N d hb hSeed) (by norm_num)

private theorem n101520 : subboxRatio N d hb 5 ![8,8,10]≤(1031949838979/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(128040048799/125000000000:ℝ)) (P:=(1031949838979/1000000000000:ℝ)) (Y:=(1335866657/1000000000000:ℝ)) (E:=(7990463059/500000000000:ℝ)) (C:=(191179260587/1000000000000:ℝ)) (L:=(255389999/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93279 N d hb hSeed) (n101519 N d hb hSeed) (n97547 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n101522 : subboxTail N d hb 5 ![8,8,10]≤(798949917/50000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1031949838979/1000000000000:ℝ)) (E:=(798949917/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n101520 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n101686 : subboxTail N d hb 8 ![8,10,10]≤(209973389/100000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(2120082011/100000000000:ℝ)) (B:=(209973389/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n97726 N d hb hSeed) (by norm_num)

private theorem n101687 : subboxRatio N d hb 5 ![8,10,10]≤(208471529701/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1031949838979/1000000000000:ℝ)) (P:=(208471529701/200000000000:ℝ)) (Y:=(209973389/100000000000:ℝ)) (E:=(2120082011/100000000000:ℝ)) (C:=(214062732341/1000000000000:ℝ)) (L:=(449474773/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n101520 N d hb hSeed) (n101686 N d hb hSeed) (n97726 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n101690 : subboxTail N d hb 5 ![8,10,10]≤(21188332389/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(208471529701/200000000000:ℝ)) (E:=(21188332389/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n101687 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n101966 : subboxRatio N d hb 5 ![10,10,10]≤(528400398089/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(208471529701/200000000000:ℝ)) (P:=(528400398089/500000000000:ℝ)) (Y:=(1682909329/500000000000:ℝ)) (E:=(569457991/20000000000:ℝ)) (C:=(240864434837/1000000000000:ℝ)) (L:=(101338251/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n101687 N d hb hSeed) (n98436 N d hb hSeed) (n98025 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n101970 : subboxTail N d hb 5 ![10,10,10]≤(5684668477/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(528400398089/500000000000:ℝ)) (E:=(5684668477/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n101966 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n101971 : subboxTail N d hb 6 ![10,10,10]≤(6972366061/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(5684668477/200000000000:ℝ)) (B:=(6972366061/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n101970 N d hb hSeed) (by norm_num)

private theorem n101972 : subboxRatio N d hb 6 ![10,10,10]≤(514041959899/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(6972366061/500000000000:ℝ)) (P:=(514041959899/500000000000:ℝ)) (n101971 N d hb hSeed) (by norm_num)

private theorem n102373 : subboxTail N d hb 10 ![10,10,12]≤(147792449/125000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(4381122011/250000000000:ℝ)) (B:=(147792449/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n98448 N d hb hSeed) (by norm_num)

private theorem n102374 : subboxRatio N d hb 6 ![10,10,12]≤(103494373837/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(514041959899/500000000000:ℝ)) (P:=(103494373837/100000000000:ℝ)) (Y:=(147792449/125000000000:ℝ)) (E:=(4381122011/250000000000:ℝ)) (C:=(129872873899/500000000000:ℝ)) (L:=(307107681/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n101972 N d hb hSeed) (n102373 N d hb hSeed) (n98448 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n102376 : subboxTail N d hb 6 ![10,10,12]≤(4266896/244140625:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(103494373837/100000000000:ℝ)) (E:=(4266896/244140625:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n102374 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n102787 : subboxTail N d hb 10 ![10,12,12]≤(53783113/31250000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(10976087303/500000000000:ℝ)) (B:=(53783113/31250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n98888 N d hb hSeed) (by norm_num)

private theorem n102788 : subboxRatio N d hb 6 ![10,12,12]≤(1043727243037/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(103494373837/100000000000:ℝ)) (P:=(1043727243037/1000000000000:ℝ)) (Y:=(53783113/31250000000:ℝ)) (E:=(10976087303/500000000000:ℝ)) (C:=(8750023201/31250000000:ℝ)) (L:=(48189797/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n102374 N d hb hSeed) (n102787 N d hb hSeed) (n98888 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n102792 : subboxTail N d hb 6 ![10,12,12]≤(10937041363/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1043727243037/1000000000000:ℝ)) (E:=(10937041363/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n102788 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n103326 : subboxRatio N d hb 6 ![12,12,12]≤(1055093803461/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1043727243037/1000000000000:ℝ)) (P:=(1055093803461/1000000000000:ℝ)) (Y:=(2535431947/1000000000000:ℝ)) (E:=(27696900761/1000000000000:ℝ)) (C:=(151279609919/500000000000:ℝ)) (L:=(767118311/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n102788 N d hb hSeed) (n99919 N d hb hSeed) (n99454 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n103332 : subboxTail N d hb 6 ![12,12,12]≤(27567836981/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1055093803461/1000000000000:ℝ)) (E:=(27567836981/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n103326 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n103333 : subboxTail N d hb 7 ![12,12,12]≤(3030398923/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(27567836981/1000000000000:ℝ)) (B:=(3030398923/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n103332 N d hb hSeed) (by norm_num)

private theorem n103334 : subboxRatio N d hb 7 ![12,12,12]≤(1030533572171/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(3030398923/200000000000:ℝ)) (P:=(1030533572171/1000000000000:ℝ)) (n103333 N d hb hSeed) (by norm_num)

private theorem n103342 : subboxTail N d hb 8 ![12,12,12]≤(33311709/4000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(27567836981/1000000000000:ℝ)) (B:=(33311709/4000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n103332 N d hb hSeed) (by norm_num)

private theorem n103343 : subboxRatio N d hb 8 ![12,12,12]≤(1016725208873/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(33311709/4000000000:ℝ)) (P:=(1016725208873/1000000000000:ℝ)) (n103342 N d hb hSeed) (by norm_num)

private theorem n103796 : subboxRatio N d hb 7 ![12,12,14]≤(207329051713/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1030533572171/1000000000000:ℝ)) (P:=(207329051713/200000000000:ℝ)) (Y:=(53170727/50000000000:ℝ)) (E:=(4608042987/250000000000:ℝ)) (C:=(319484970407/1000000000000:ℝ)) (L:=(169872481/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n103334 N d hb hSeed) (n100298 N d hb hSeed) (n99936 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n103804 : subboxTail N d hb 12 ![12,12,16]≤(1331403851/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(12102447453/1000000000000:ℝ)) (B:=(1331403851/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n100313 N d hb hSeed) (by norm_num)

private theorem n103805 : subboxRatio N d hb 8 ![12,12,14]≤(127584114721/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1016725208873/1000000000000:ℝ)) (P:=(127584114721/125000000000:ℝ)) (Y:=(1331403851/1000000000000:ℝ)) (E:=(12102447453/1000000000000:ℝ)) (C:=(66335849823/200000000000:ℝ)) (L:=(441599029/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n103343 N d hb hSeed) (n103804 N d hb hSeed) (n100313 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n103807 : subboxTail N d hb 8 ![12,12,14]≤(2584390873/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(127584114721/125000000000:ℝ)) (E:=(2584390873/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n103805 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n104156 : subboxRatio N d hb 8 ![12,12,16]≤(128003441073/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1016725208873/1000000000000:ℝ)) (P:=(128003441073/125000000000:ℝ)) (Y:=(1331403851/1000000000000:ℝ)) (E:=(12102447453/1000000000000:ℝ)) (C:=(110011124293/1000000000000:ℝ)) (L:=(73234617/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n103343 N d hb hSeed) (n103804 N d hb hSeed) (n100313 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n104159 : subboxTail N d hb 8 ![12,12,16]≤(6007749373/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(128003441073/125000000000:ℝ)) (E:=(6007749373/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n104156 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n104264 : subboxTail N d hb 12 ![12,14,14]≤(1465943043/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(11114032029/500000000000:ℝ)) (B:=(1465943043/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n100432 N d hb hSeed) (by norm_num)

private theorem n104265 : subboxRatio N d hb 7 ![12,14,14]≤(1044149975527/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(207329051713/200000000000:ℝ)) (P:=(1044149975527/1000000000000:ℝ)) (Y:=(1465943043/1000000000000:ℝ)) (E:=(11114032029/500000000000:ℝ)) (C:=(337043676013/1000000000000:ℝ)) (L:=(30880427/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n103796 N d hb hSeed) (n104264 N d hb hSeed) (n100432 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n104270 : subboxTail N d hb 7 ![12,14,14]≤(4417151103/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1044149975527/1000000000000:ℝ)) (E:=(4417151103/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n104265 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n104631 : subboxRatio N d hb 7 ![14,14,14]≤(131678971621/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1044149975527/1000000000000:ℝ)) (P:=(131678971621/125000000000:ℝ)) (Y:=(407517739/200000000000:ℝ)) (E:=(1683441343/62500000000:ℝ)) (C:=(356056911553/1000000000000:ℝ)) (L:=(725497537/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n104265 N d hb hSeed) (n101083 N d hb hSeed) (n100822 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n104639 : subboxTail N d hb 7 ![14,14,14]≤(3341872739/125000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(131678971621/125000000000:ℝ)) (E:=(3341872739/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n104631 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n104640 : subboxTail N d hb 8 ![14,14,14]≤(15935915653/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(3341872739/125000000000:ℝ)) (B:=(15935915653/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n104639 N d hb hSeed) (by norm_num)

private theorem n104641 : subboxRatio N d hb 8 ![14,14,14]≤(516062892357/500000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(15935915653/1000000000000:ℝ)) (P:=(516062892357/500000000000:ℝ)) (n104640 N d hb hSeed) (by norm_num)

private theorem n104888 : subboxTail N d hb 12 ![14,14,14]≤(125731921/62500000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(3341872739/125000000000:ℝ)) (B:=(125731921/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n104639 N d hb hSeed) (by norm_num)

private theorem n104889 : subboxRatio N d hb 7 ![14,14,16]≤(265467059097/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1044149975527/1000000000000:ℝ)) (P:=(265467059097/250000000000:ℝ)) (Y:=(125731921/62500000000:ℝ)) (E:=(3341872739/125000000000:ℝ)) (C:=(15779692079/125000000000:ℝ)) (L:=(253953407/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n104265 N d hb hSeed) (n104888 N d hb hSeed) (n104639 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n104892 : subboxTail N d hb 7 ![14,14,16]≤(30963776449/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(265467059097/250000000000:ℝ)) (E:=(30963776449/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n104889 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n104903 : subboxTail N d hb 14 ![14,14,16]≤(239688863/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=14) (Y:=(30963776449/1000000000000:ℝ)) (B:=(239688863/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n104892 N d hb hSeed) (by norm_num)

private theorem n104904 : subboxRatio N d hb 8 ![14,14,16]≤(207513240797/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(516062892357/500000000000:ℝ)) (P:=(207513240797/200000000000:ℝ)) (Y:=(239688863/250000000000:ℝ)) (E:=(30963776449/1000000000000:ℝ)) (C:=(23157700027/62500000000:ℝ)) (L:=(177620569/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n104641 N d hb hSeed) (n104903 N d hb hSeed) (n104892 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n104906 : subboxTail N d hb 8 ![14,14,16]≤(4697433361/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(207513240797/200000000000:ℝ)) (E:=(4697433361/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n104904 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n105036 : subboxRatio N d hb 8 ![14,16,16]≤(1044057244473/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(207513240797/200000000000:ℝ)) (P:=(1044057244473/1000000000000:ℝ)) (Y:=(640355477/500000000000:ℝ)) (E:=(11119491629/500000000000:ℝ)) (C:=(386170177757/1000000000000:ℝ)) (L:=(61821547/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n104904 N d hb hSeed) (n101360 N d hb hSeed) (n101244 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n105041 : subboxTail N d hb 8 ![14,16,16]≤(11019661119/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1044057244473/1000000000000:ℝ)) (E:=(11019661119/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n105036 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n105048 : subboxTail N d hb 11 ![14,16,16]≤(658881913/125000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=11) (Y:=(11019661119/500000000000:ℝ)) (B:=(658881913/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n105041 N d hb hSeed) (by norm_num)

private theorem n105167 : subboxTail N d hb 14 ![16,16,16]≤(213116089/125000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(26188935293/1000000000000:ℝ)) (B:=(213116089/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n101386 N d hb hSeed) (by norm_num)

private theorem n105168 : subboxRatio N d hb 8 ![16,16,16]≤(525916688013/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1044057244473/1000000000000:ℝ)) (P:=(525916688013/500000000000:ℝ)) (Y:=(213116089/125000000000:ℝ)) (E:=(26188935293/1000000000000:ℝ)) (C:=(100570236019/250000000000:ℝ)) (L:=(685860331/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n105036 N d hb hSeed) (n105167 N d hb hSeed) (n101386 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n105176 : subboxTail N d hb 8 ![16,16,16]≤(25934119021/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(525916688013/500000000000:ℝ)) (E:=(25934119021/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n105168 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n105309 : subboxTail N d hb 8 ![8,8,10]≤(667804417/500000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(798949917/50000000000:ℝ)) (B:=(667804417/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n101522 N d hb hSeed) (by norm_num)

private theorem n105310 : subboxRatio N d hb 5 ![8,8,10]≤(103194957041/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(128040048799/125000000000:ℝ)) (P:=(103194957041/100000000000:ℝ)) (Y:=(667804417/500000000000:ℝ)) (E:=(798949917/50000000000:ℝ)) (C:=(191170035521/1000000000000:ℝ)) (L:=(63832097/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93279 N d hb hSeed) (n105309 N d hb hSeed) (n101522 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n105312 : subboxTail N d hb 5 ![8,8,10]≤(15978863953/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(103194957041/100000000000:ℝ)) (E:=(15978863953/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n105310 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n105466 : subboxTail N d hb 8 ![8,10,10]≤(2097755381/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(21188332389/1000000000000:ℝ)) (B:=(2097755381/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n101690 N d hb hSeed) (by norm_num)

private theorem n105467 : subboxRatio N d hb 5 ![8,10,10]≤(208471057687/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(103194957041/100000000000:ℝ)) (P:=(208471057687/200000000000:ℝ)) (Y:=(2097755381/1000000000000:ℝ)) (E:=(21188332389/1000000000000:ℝ)) (C:=(214012288471/1000000000000:ℝ)) (L:=(448945429/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n105310 N d hb hSeed) (n105466 N d hb hSeed) (n101690 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n105470 : subboxTail N d hb 5 ![8,10,10]≤(5296787691/250000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(208471057687/200000000000:ℝ)) (E:=(5296787691/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n105467 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n105730 : subboxTail N d hb 8 ![10,10,10]≤(1678225203/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(5684668477/200000000000:ℝ)) (B:=(1678225203/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n101970 N d hb hSeed) (by norm_num)

private theorem n105731 : subboxRatio N d hb 5 ![10,10,10]≤(1056788448631/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(208471057687/200000000000:ℝ)) (P:=(1056788448631/1000000000000:ℝ)) (Y:=(1678225203/500000000000:ℝ)) (E:=(5684668477/200000000000:ℝ)) (C:=(48139331421/200000000000:ℝ)) (L:=(100985799/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n105467 N d hb hSeed) (n105730 N d hb hSeed) (n101970 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n105735 : subboxTail N d hb 5 ![10,10,10]≤(5683430727/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1056788448631/1000000000000:ℝ)) (E:=(5683430727/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n105731 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n105736 : subboxTail N d hb 6 ![10,10,10]≤(6970544349/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(5683430727/200000000000:ℝ)) (B:=(6970544349/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n105735 N d hb hSeed) (by norm_num)

private theorem n105737 : subboxRatio N d hb 6 ![10,10,10]≤(1028076531351/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(6970544349/500000000000:ℝ)) (P:=(1028076531351/1000000000000:ℝ)) (n105736 N d hb hSeed) (by norm_num)

private theorem n106121 : subboxTail N d hb 10 ![10,10,12]≤(7356423/6250000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(4266896/244140625:ℝ)) (B:=(7356423/6250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n102376 N d hb hSeed) (by norm_num)

private theorem n106122 : subboxRatio N d hb 6 ![10,10,12]≤(1034929936129/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1028076531351/1000000000000:ℝ)) (P:=(1034929936129/1000000000000:ℝ)) (Y:=(7356423/6250000000:ℝ)) (E:=(4266896/244140625:ℝ)) (C:=(259511934631/1000000000000:ℝ)) (L:=(30545273/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n105737 N d hb hSeed) (n106121 N d hb hSeed) (n102376 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n106124 : subboxTail N d hb 6 ![10,10,12]≤(17470298571/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(1034929936129/1000000000000:ℝ)) (E:=(17470298571/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n106122 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n106526 : subboxTail N d hb 10 ![10,12,12]≤(1710867661/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(10937041363/500000000000:ℝ)) (B:=(1710867661/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n102792 N d hb hSeed) (by norm_num)

private theorem n106527 : subboxRatio N d hb 6 ![10,12,12]≤(130462670891/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1034929936129/1000000000000:ℝ)) (P:=(130462670891/125000000000:ℝ)) (Y:=(1710867661/1000000000000:ℝ)) (E:=(10937041363/500000000000:ℝ)) (C:=(279668326417/1000000000000:ℝ)) (L:=(95695099/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n106122 N d hb hSeed) (n106526 N d hb hSeed) (n102792 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n106531 : subboxTail N d hb 6 ![10,12,12]≤(21861126199/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(130462670891/125000000000:ℝ)) (E:=(21861126199/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n106527 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n107057 : subboxTail N d hb 10 ![12,12,12]≤(2515771271/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(27567836981/1000000000000:ℝ)) (B:=(2515771271/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n103332 N d hb hSeed) (by norm_num)

private theorem n107058 : subboxRatio N d hb 6 ![12,12,12]≤(1055045104929/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(130462670891/125000000000:ℝ)) (P:=(1055045104929/1000000000000:ℝ)) (Y:=(2515771271/1000000000000:ℝ)) (E:=(27567836981/1000000000000:ℝ)) (C:=(75522131603/250000000000:ℝ)) (L:=(189996409/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n106527 N d hb hSeed) (n107057 N d hb hSeed) (n103332 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n107064 : subboxTail N d hb 6 ![12,12,12]≤(26897883/976562500:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1055045104929/1000000000000:ℝ)) (E:=(26897883/976562500:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n107058 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n107065 : subboxTail N d hb 7 ![12,12,12]≤(3784086671/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(26897883/976562500:ℝ)) (B:=(3784086671/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n107064 N d hb hSeed) (by norm_num)

private theorem n107066 : subboxRatio N d hb 7 ![12,12,12]≤(1030501802359/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(3784086671/250000000000:ℝ)) (P:=(1030501802359/1000000000000:ℝ)) (n107065 N d hb hSeed) (by norm_num)

private theorem n107071 : subboxTail N d hb 8 ![12,12,12]≤(332723953/40000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(26897883/976562500:ℝ)) (B:=(332723953/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n107064 N d hb hSeed) (by norm_num)

private theorem n107072 : subboxRatio N d hb 8 ![12,12,12]≤(1016705388419/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(332723953/40000000000:ℝ)) (P:=(1016705388419/1000000000000:ℝ)) (n107071 N d hb hSeed) (by norm_num)

private theorem n107506 : subboxTail N d hb 12 ![12,12,14]≤(1051059459/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(2584390873/250000000000:ℝ)) (B:=(1051059459/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n103807 N d hb hSeed) (by norm_num)

private theorem n107507 : subboxRatio N d hb 7 ![12,12,14]≤(518298907717/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1030501802359/1000000000000:ℝ)) (P:=(518298907717/500000000000:ℝ)) (Y:=(1051059459/1000000000000:ℝ)) (E:=(2584390873/250000000000:ℝ)) (C:=(159431654079/500000000000:ℝ)) (L:=(41893037/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n107066 N d hb hSeed) (n107506 N d hb hSeed) (n103807 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n107514 : subboxTail N d hb 12 ![12,12,16]≤(20579401/15625000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(6007749373/500000000000:ℝ)) (B:=(20579401/15625000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n104159 N d hb hSeed) (by norm_num)

private theorem n107515 : subboxRatio N d hb 8 ![12,12,14]≤(127579790187/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1016705388419/1000000000000:ℝ)) (P:=(127579790187/125000000000:ℝ)) (Y:=(20579401/15625000000:ℝ)) (E:=(6007749373/500000000000:ℝ)) (C:=(331081908973/1000000000000:ℝ)) (L:=(436061911/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n107072 N d hb hSeed) (n107514 N d hb hSeed) (n104159 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n107517 : subboxTail N d hb 8 ![12,12,14]≤(10320259819/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(127579790187/125000000000:ℝ)) (E:=(10320259819/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n107515 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n107858 : subboxRatio N d hb 8 ![12,12,16]≤(1023983530067/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1016705388419/1000000000000:ℝ)) (P:=(1023983530067/1000000000000:ℝ)) (Y:=(20579401/15625000000:ℝ)) (E:=(6007749373/500000000000:ℝ)) (C:=(109615230449/1000000000000:ℝ)) (L:=(14437221/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n107072 N d hb hSeed) (n107514 N d hb hSeed) (n104159 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n107861 : subboxTail N d hb 8 ![12,12,16]≤(479739599/40000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1023983530067/1000000000000:ℝ)) (E:=(479739599/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n107858 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n107963 : subboxTail N d hb 12 ![12,14,14]≤(1449890831/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(4417151103/200000000000:ℝ)) (B:=(1449890831/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n104270 N d hb hSeed) (by norm_num)

private theorem n107964 : subboxRatio N d hb 7 ![12,14,14]≤(65255080061/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(518298907717/500000000000:ℝ)) (P:=(65255080061/62500000000:ℝ)) (Y:=(1449890831/1000000000000:ℝ)) (E:=(4417151103/200000000000:ℝ)) (C:=(336425740693/1000000000000:ℝ)) (L:=(121945149/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n107507 N d hb hSeed) (n107963 N d hb hSeed) (n104270 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n107969 : subboxTail N d hb 7 ![12,14,14]≤(22051358023/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(65255080061/62500000000:ℝ)) (E:=(22051358023/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n107964 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n107984 : subboxTail N d hb 11 ![12,14,14]≤(2493601001/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=11) (Y:=(22051358023/1000000000000:ℝ)) (B:=(2493601001/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n107969 N d hb hSeed) (by norm_num)

private theorem n108322 : subboxRatio N d hb 7 ![14,14,14]≤(1053330483171/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(65255080061/62500000000:ℝ)) (P:=(1053330483171/1000000000000:ℝ)) (Y:=(125731921/62500000000:ℝ)) (E:=(3341872739/125000000000:ℝ)) (C:=(71059844253/200000000000:ℝ)) (L:=(714759257/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n107964 N d hb hSeed) (n104888 N d hb hSeed) (n104639 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n108330 : subboxTail N d hb 7 ![14,14,14]≤(26684228519/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1053330483171/1000000000000:ℝ)) (E:=(26684228519/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n108322 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n108331 : subboxTail N d hb 8 ![14,14,14]≤(248458531/15625000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(26684228519/1000000000000:ℝ)) (B:=(248458531/15625000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n108330 N d hb hSeed) (by norm_num)

private theorem n108332 : subboxRatio N d hb 8 ![14,14,14]≤(1032055544773/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(248458531/15625000000:ℝ)) (P:=(1032055544773/1000000000000:ℝ)) (n108331 N d hb hSeed) (by norm_num)

private theorem n108586 : subboxTail N d hb 14 ![14,14,16]≤(953588673/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(4697433361/250000000000:ℝ)) (B:=(953588673/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n104906 N d hb hSeed) (by norm_num)

private theorem n108587 : subboxRatio N d hb 8 ![14,14,16]≤(518740827441/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1032055544773/1000000000000:ℝ)) (P:=(518740827441/500000000000:ℝ)) (Y:=(953588673/1000000000000:ℝ)) (E:=(4697433361/250000000000:ℝ)) (C:=(370237286987/1000000000000:ℝ)) (L:=(353054083/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n108332 N d hb hSeed) (n108586 N d hb hSeed) (n104906 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n108589 : subboxTail N d hb 8 ![14,14,16]≤(18747414197/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(518740827441/500000000000:ℝ)) (E:=(18747414197/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n108587 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n108711 : subboxTail N d hb 14 ![14,16,16]≤(1260656917/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(11019661119/500000000000:ℝ)) (B:=(1260656917/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n105041 N d hb hSeed) (by norm_num)

private theorem n108712 : subboxRatio N d hb 8 ![14,16,16]≤(521972670903/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(518740827441/500000000000:ℝ)) (P:=(521972670903/500000000000:ℝ)) (Y:=(1260656917/1000000000000:ℝ)) (E:=(658881913/125000000000:ℝ)) (C:=(4816256097/12500000000:ℝ)) (L:=(19429269/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n108587 N d hb hSeed) (n108711 N d hb hSeed) (n105048 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n108717 : subboxTail N d hb 8 ![14,16,16]≤(21983289527/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(521972670903/500000000000:ℝ)) (E:=(21983289527/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n108712 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n108839 : subboxTail N d hb 14 ![16,16,16]≤(419001071/250000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(25934119021/1000000000000:ℝ)) (B:=(419001071/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n105176 N d hb hSeed) (by norm_num)

private theorem n108840 : subboxRatio N d hb 8 ![16,16,16]≤(525841894001/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(521972670903/500000000000:ℝ)) (P:=(525841894001/500000000000:ℝ)) (Y:=(419001071/250000000000:ℝ)) (E:=(25934119021/1000000000000:ℝ)) (C:=(401298812793/1000000000000:ℝ)) (L:=(672578529/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n108712 N d hb hSeed) (n108839 N d hb hSeed) (n105176 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n108848 : subboxTail N d hb 8 ![16,16,16]≤(6464793599/250000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(525841894001/500000000000:ℝ)) (E:=(6464793599/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n108840 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n108981 : subboxTail N d hb 8 ![8,8,10]≤(1335590861/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(15978863953/1000000000000:ℝ)) (B:=(1335590861/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n105312 N d hb hSeed) (by norm_num)

private theorem n108982 : subboxRatio N d hb 5 ![8,8,10]≤(128993693961/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(128040048799/125000000000:ℝ)) (P:=(128993693961/125000000000:ℝ)) (Y:=(1335590861/1000000000000:ℝ)) (E:=(15978863953/1000000000000:ℝ)) (C:=(47792348087/250000000000:ℝ)) (L:=(255324093/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93279 N d hb hSeed) (n108981 N d hb hSeed) (n105312 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n108984 : subboxTail N d hb 5 ![8,8,10]≤(3195770917/200000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(128993693961/125000000000:ℝ)) (E:=(3195770917/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n108982 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n109127 : subboxTail N d hb 8 ![8,10,10]≤(524392051/250000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(5296787691/250000000000:ℝ)) (B:=(524392051/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n105470 N d hb hSeed) (by norm_num)

private theorem n109128 : subboxRatio N d hb 5 ![8,10,10]≤(208471014719/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(128993693961/125000000000:ℝ)) (P:=(208471014719/200000000000:ℝ)) (Y:=(524392051/250000000000:ℝ)) (E:=(5296787691/250000000000:ℝ)) (C:=(214007514341/1000000000000:ℝ)) (L:=(448895357/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n108982 N d hb hSeed) (n109127 N d hb hSeed) (n105470 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n109131 : subboxTail N d hb 5 ![8,10,10]≤(21187043199/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(208471014719/200000000000:ℝ)) (E:=(21187043199/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n109128 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n109380 : subboxTail N d hb 8 ![10,10,10]≤(3355281177/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(5683430727/200000000000:ℝ)) (B:=(3355281177/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n105735 N d hb hSeed) (by norm_num)

private theorem n109381 : subboxRatio N d hb 5 ![10,10,10]≤(1056787008443/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(208471014719/200000000000:ℝ)) (P:=(1056787008443/1000000000000:ℝ)) (Y:=(3355281177/1000000000000:ℝ)) (E:=(5683430727/200000000000:ℝ)) (C:=(240675692531/1000000000000:ℝ)) (L:=(40376731/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n109128 N d hb hSeed) (n109380 N d hb hSeed) (n105735 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n109385 : subboxTail N d hb 5 ![10,10,10]≤(5683286359/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1056787008443/1000000000000:ℝ)) (E:=(5683286359/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n109381 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n109386 : subboxTail N d hb 6 ![10,10,10]≤(3485165937/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(5683286359/200000000000:ℝ)) (B:=(3485165937/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n109385 N d hb hSeed) (by norm_num)

private theorem n109387 : subboxRatio N d hb 6 ![10,10,10]≤(514037834801/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(3485165937/250000000000:ℝ)) (P:=(514037834801/500000000000:ℝ)) (n109386 N d hb hSeed) (by norm_num)

private theorem n109753 : subboxTail N d hb 10 ![10,10,12]≤(588126231/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(17470298571/1000000000000:ℝ)) (B:=(588126231/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n106124 N d hb hSeed) (by norm_num)

private theorem n109754 : subboxRatio N d hb 6 ![10,10,12]≤(1034928183267/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(514037834801/500000000000:ℝ)) (P:=(1034928183267/1000000000000:ℝ)) (Y:=(588126231/500000000000:ℝ)) (E:=(17470298571/1000000000000:ℝ)) (C:=(64869435367/250000000000:ℝ)) (L:=(76302833/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n109387 N d hb hSeed) (n109753 N d hb hSeed) (n106124 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n109756 : subboxTail N d hb 6 ![10,10,12]≤(17469421337/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(1034928183267/1000000000000:ℝ)) (E:=(17469421337/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n109754 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n110141 : subboxTail N d hb 10 ![10,12,12]≤(213647377/125000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(21861126199/1000000000000:ℝ)) (B:=(213647377/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n106531 N d hb hSeed) (by norm_num)

private theorem n110142 : subboxRatio N d hb 6 ![10,12,12]≤(104369772569/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1034928183267/1000000000000:ℝ)) (P:=(104369772569/100000000000:ℝ)) (Y:=(213647377/125000000000:ℝ)) (E:=(21861126199/1000000000000:ℝ)) (C:=(139806548717/500000000000:ℝ)) (L:=(238954419/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n109754 N d hb hSeed) (n110141 N d hb hSeed) (n106531 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n110146 : subboxTail N d hb 6 ![10,12,12]≤(5464825717/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(104369772569/100000000000:ℝ)) (E:=(5464825717/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n110142 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n110665 : subboxTail N d hb 10 ![12,12,12]≤(2512060501/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(26897883/976562500:ℝ)) (B:=(2512060501/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n107064 N d hb hSeed) (by norm_num)

private theorem n110666 : subboxRatio N d hb 6 ![12,12,12]≤(263759354853/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(104369772569/100000000000:ℝ)) (P:=(263759354853/250000000000:ℝ)) (Y:=(2512060501/1000000000000:ℝ)) (E:=(26897883/976562500:ℝ)) (C:=(75499839377/250000000000:ℝ)) (L:=(758640657/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n110142 N d hb hSeed) (n110665 N d hb hSeed) (n107064 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n110672 : subboxTail N d hb 6 ![12,12,12]≤(688489517/25000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(263759354853/250000000000:ℝ)) (E:=(688489517/25000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n110666 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n110673 : subboxTail N d hb 7 ![12,12,12]≤(3783469343/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(688489517/25000000000:ℝ)) (B:=(3783469343/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n110672 N d hb hSeed) (by norm_num)

private theorem n110674 : subboxRatio N d hb 7 ![12,12,12]≤(1030496788989/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(3783469343/250000000000:ℝ)) (P:=(1030496788989/1000000000000:ℝ)) (n110673 N d hb hSeed) (by norm_num)

private theorem n110679 : subboxTail N d hb 8 ![12,12,12]≤(8316547989/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(688489517/25000000000:ℝ)) (B:=(8316547989/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n110672 N d hb hSeed) (by norm_num)

private theorem n110680 : subboxRatio N d hb 8 ![12,12,12]≤(1016702260949/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(8316547989/1000000000000:ℝ)) (P:=(1016702260949/1000000000000:ℝ)) (n110679 N d hb hSeed) (by norm_num)

private theorem n111113 : subboxTail N d hb 12 ![12,12,14]≤(16381587/15625000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(10320259819/1000000000000:ℝ)) (B:=(16381587/15625000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n107517 N d hb hSeed) (by norm_num)

private theorem n111114 : subboxRatio N d hb 7 ![12,12,14]≤(1036589761769/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1030496788989/1000000000000:ℝ)) (P:=(1036589761769/1000000000000:ℝ)) (Y:=(16381587/15625000000:ℝ)) (E:=(10320259819/1000000000000:ℝ)) (C:=(79682447717/250000000000:ℝ)) (L:=(334163187/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n110674 N d hb hSeed) (n111113 N d hb hSeed) (n107517 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n111120 : subboxTail N d hb 12 ![12,12,16]≤(1313464577/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(479739599/40000000000:ℝ)) (B:=(1313464577/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n107861 N d hb hSeed) (by norm_num)

private theorem n111121 : subboxRatio N d hb 8 ![12,12,14]≤(127578972793/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1016702260949/1000000000000:ℝ)) (P:=(127578972793/125000000000:ℝ)) (Y:=(1313464577/1000000000000:ℝ)) (E:=(479739599/40000000000:ℝ)) (C:=(330930194181/1000000000000:ℝ)) (L:=(434665087/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n110680 N d hb hSeed) (n111120 N d hb hSeed) (n107861 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n111123 : subboxTail N d hb 8 ![12,12,14]≤(10316989199/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(127578972793/125000000000:ℝ)) (E:=(10316989199/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n111121 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n111461 : subboxRatio N d hb 8 ![12,12,16]≤(511987469663/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1016702260949/1000000000000:ℝ)) (P:=(511987469663/500000000000:ℝ)) (Y:=(1313464577/1000000000000:ℝ)) (E:=(479739599/40000000000:ℝ)) (C:=(109514793421/1000000000000:ℝ)) (L:=(143843801/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n110680 N d hb hSeed) (n111120 N d hb hSeed) (n107861 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n111464 : subboxTail N d hb 8 ![12,12,16]≤(11989192751/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(511987469663/500000000000:ℝ)) (E:=(11989192751/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n111461 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n111566 : subboxTail N d hb 12 ![12,14,14]≤(1446021897/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(22051358023/1000000000000:ℝ)) (B:=(1446021897/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n107969 N d hb hSeed) (by norm_num)

private theorem n111567 : subboxRatio N d hb 7 ![12,14,14]≤(261017173921/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=11) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1036589761769/1000000000000:ℝ)) (P:=(261017173921/250000000000:ℝ)) (Y:=(1446021897/1000000000000:ℝ)) (E:=(2493601001/1000000000000:ℝ)) (C:=(84068988179/250000000000:ℝ)) (L:=(486262391/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n111114 N d hb hSeed) (n111566 N d hb hSeed) (n107984 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n111572 : subboxTail N d hb 7 ![12,14,14]≤(11022528097/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(261017173921/250000000000:ℝ)) (E:=(11022528097/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n111567 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n111584 : subboxTail N d hb 10 ![12,14,14]≤(4298349537/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=10) (Y:=(11022528097/500000000000:ℝ)) (B:=(4298349537/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n111572 N d hb hSeed) (by norm_num)

private theorem n111918 : subboxTail N d hb 12 ![14,14,14]≤(2005168303/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(26684228519/1000000000000:ℝ)) (B:=(2005168303/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n108330 N d hb hSeed) (by norm_num)

private theorem n111919 : subboxRatio N d hb 7 ![14,14,14]≤(263327625083/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(261017173921/250000000000:ℝ)) (P:=(263327625083/250000000000:ℝ)) (Y:=(2005168303/1000000000000:ℝ)) (E:=(26684228519/1000000000000:ℝ)) (C:=(71021275467/200000000000:ℝ)) (L:=(178012013/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n111567 N d hb hSeed) (n111918 N d hb hSeed) (n108330 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n111927 : subboxTail N d hb 7 ![14,14,14]≤(416784621/15625000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(263327625083/250000000000:ℝ)) (E:=(416784621/15625000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n111919 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n111928 : subboxTail N d hb 8 ![14,14,14]≤(15894527089/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(416784621/15625000000:ℝ)) (B:=(15894527089/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n111927 N d hb hSeed) (by norm_num)

private theorem n111929 : subboxRatio N d hb 8 ![14,14,14]≤(103204169017/100000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(15894527089/1000000000000:ℝ)) (P:=(103204169017/100000000000:ℝ)) (n111928 N d hb hSeed) (by norm_num)

private theorem n112177 : subboxTail N d hb 14 ![14,14,16]≤(237458333/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(18747414197/1000000000000:ℝ)) (B:=(237458333/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n108589 N d hb hSeed) (by norm_num)

private theorem n112178 : subboxRatio N d hb 8 ![14,14,16]≤(1037462936921/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(103204169017/100000000000:ℝ)) (P:=(1037462936921/1000000000000:ℝ)) (Y:=(237458333/250000000000:ℝ)) (E:=(18747414197/1000000000000:ℝ)) (C:=(370028643653/1000000000000:ℝ)) (L:=(351465539/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n111929 N d hb hSeed) (n112177 N d hb hSeed) (n108589 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n112180 : subboxTail N d hb 8 ![14,14,16]≤(4684511337/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1037462936921/1000000000000:ℝ)) (E:=(4684511337/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n112178 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n112300 : subboxTail N d hb 14 ![14,16,16]≤(1255053357/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(21983289527/1000000000000:ℝ)) (B:=(1255053357/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n108717 N d hb hSeed) (by norm_num)

private theorem n112301 : subboxRatio N d hb 8 ![14,16,16]≤(1043919713457/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1037462936921/1000000000000:ℝ)) (P:=(1043919713457/1000000000000:ℝ)) (Y:=(1255053357/1000000000000:ℝ)) (E:=(21983289527/1000000000000:ℝ)) (C:=(96263839291/250000000000:ℝ)) (L:=(241632509/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n112178 N d hb hSeed) (n112300 N d hb hSeed) (n108717 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n112306 : subboxTail N d hb 8 ![14,16,16]≤(21970456773/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1043919713457/1000000000000:ℝ)) (E:=(21970456773/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n112301 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n112428 : subboxTail N d hb 14 ![16,16,16]≤(1667537643/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(6464793599/250000000000:ℝ)) (B:=(1667537643/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n108848 N d hb hSeed) (by norm_num)

private theorem n112429 : subboxRatio N d hb 8 ![16,16,16]≤(525824100909/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1043919713457/1000000000000:ℝ)) (P:=(525824100909/500000000000:ℝ)) (Y:=(1667537643/1000000000000:ℝ)) (E:=(6464793599/250000000000:ℝ)) (C:=(16040343159/40000000000:ℝ)) (L:=(6686969/10000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n112301 N d hb hSeed) (n112428 N d hb hSeed) (n108848 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n112437 : subboxTail N d hb 8 ![16,16,16]≤(12920672801/500000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(525824100909/500000000000:ℝ)) (E:=(12920672801/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n112429 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n112444 : subboxTail N d hb 11 ![16,16,16]≤(1640111239/250000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=11) (Y:=(12920672801/500000000000:ℝ)) (B:=(1640111239/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n112437 N d hb hSeed) (by norm_num)

private theorem n112570 : subboxTail N d hb 8 ![8,8,10]≤(166948701/125000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(3195770917/200000000000:ℝ)) (B:=(166948701/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n108984 N d hb hSeed) (by norm_num)

private theorem n112571 : subboxRatio N d hb 5 ![8,8,10]≤(1031949550383/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(128040048799/125000000000:ℝ)) (P:=(1031949550383/1000000000000:ℝ)) (Y:=(166948701/125000000000:ℝ)) (E:=(3195770917/200000000000:ℝ)) (C:=(95584673751/500000000000:ℝ)) (L:=(255323793/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93279 N d hb hSeed) (n112570 N d hb hSeed) (n108984 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n112573 : subboxTail N d hb 5 ![8,8,10]≤(3994713483/250000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1031949550383/1000000000000:ℝ)) (E:=(3994713483/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n112571 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n112705 : subboxTail N d hb 8 ![8,10,10]≤(1048775583/500000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(21187043199/1000000000000:ℝ)) (B:=(1048775583/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n109131 N d hb hSeed) (by norm_num)

private theorem n112706 : subboxRatio N d hb 5 ![8,10,10]≤(1042355054543/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1031949550383/1000000000000:ℝ)) (P:=(1042355054543/1000000000000:ℝ)) (Y:=(1048775583/500000000000:ℝ)) (E:=(21187043199/1000000000000:ℝ)) (C:=(214007079783/1000000000000:ℝ)) (L:=(448890799/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n112571 N d hb hSeed) (n112705 N d hb hSeed) (n109131 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n112709 : subboxTail N d hb 5 ![8,10,10]≤(21187033661/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(1042355054543/1000000000000:ℝ)) (E:=(21187033661/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n112706 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n112938 : subboxTail N d hb 8 ![10,10,10]≤(3355144811/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(5683286359/200000000000:ℝ)) (B:=(3355144811/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n109385 N d hb hSeed) (by norm_num)

private theorem n112939 : subboxRatio N d hb 5 ![10,10,10]≤(528393424041/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1042355054543/1000000000000:ℝ)) (P:=(528393424041/500000000000:ℝ)) (Y:=(3355144811/1000000000000:ℝ)) (E:=(5683286359/200000000000:ℝ)) (C:=(48134649419/200000000000:ℝ)) (L:=(201873399/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n112706 N d hb hSeed) (n112938 N d hb hSeed) (n109385 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n112943 : subboxTail N d hb 5 ![10,10,10]≤(1420817571/50000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(528393424041/500000000000:ℝ)) (E:=(1420817571/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n112939 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n112944 : subboxTail N d hb 6 ![10,10,10]≤(13940616431/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(1420817571/50000000000:ℝ)) (B:=(13940616431/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n112943 N d hb hSeed) (by norm_num)

private theorem n112945 : subboxRatio N d hb 6 ![10,10,10]≤(1028075573649/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(13940616431/1000000000000:ℝ)) (P:=(1028075573649/1000000000000:ℝ)) (n112944 N d hb hSeed) (by norm_num)

private theorem n113287 : subboxTail N d hb 10 ![10,10,12]≤(588077013/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(17469421337/1000000000000:ℝ)) (B:=(588077013/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n109756 N d hb hSeed) (by norm_num)

private theorem n113288 : subboxRatio N d hb 6 ![10,10,12]≤(517463988481/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1028075573649/1000000000000:ℝ)) (P:=(517463988481/500000000000:ℝ)) (Y:=(588077013/500000000000:ℝ)) (E:=(17469421337/1000000000000:ℝ)) (C:=(129736699217/500000000000:ℝ)) (L:=(152590341/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n112945 N d hb hSeed) (n113287 N d hb hSeed) (n109756 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n113290 : subboxTail N d hb 6 ![10,10,12]≤(1746931809/100000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(517463988481/500000000000:ℝ)) (E:=(1746931809/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n113288 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n113665 : subboxTail N d hb 10 ![10,12,12]≤(213617679/125000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(5464825717/250000000000:ℝ)) (B:=(213617679/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n110146 N d hb hSeed) (by norm_num)

private theorem n113666 : subboxRatio N d hb 6 ![10,12,12]≤(208739452427/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(517463988481/500000000000:ℝ)) (P:=(208739452427/200000000000:ℝ)) (Y:=(213617679/125000000000:ℝ)) (E:=(5464825717/250000000000:ℝ)) (C:=(69901330873/250000000000:ℝ)) (L:=(477829121/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n113288 N d hb hSeed) (n113665 N d hb hSeed) (n110146 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n113670 : subboxTail N d hb 6 ![10,12,12]≤(10929535379/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(208739452427/200000000000:ℝ)) (E:=(10929535379/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n113666 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n114173 : subboxTail N d hb 10 ![12,12,12]≤(100459003/40000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(688489517/25000000000:ℝ)) (B:=(100459003/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n110672 N d hb hSeed) (by norm_num)

private theorem n114174 : subboxRatio N d hb 6 ![12,12,12]≤(263759085361/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(208739452427/200000000000:ℝ)) (P:=(263759085361/250000000000:ℝ)) (Y:=(100459003/40000000000:ℝ)) (E:=(688489517/25000000000:ℝ)) (C:=(301985280229/1000000000000:ℝ)) (L:=(94803563/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n113666 N d hb hSeed) (n114173 N d hb hSeed) (n110672 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n114180 : subboxTail N d hb 6 ![12,12,12]≤(27539040469/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(263759085361/250000000000:ℝ)) (E:=(27539040469/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n114174 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n114181 : subboxTail N d hb 7 ![12,12,12]≤(1891691379/125000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(27539040469/1000000000000:ℝ)) (B:=(1891691379/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n114180 N d hb hSeed) (by norm_num)

private theorem n114182 : subboxRatio N d hb 7 ![12,12,12]≤(515248042913/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(1891691379/125000000000:ℝ)) (P:=(515248042913/500000000000:ℝ)) (n114181 N d hb hSeed) (by norm_num)

private theorem n114187 : subboxTail N d hb 8 ![12,12,12]≤(332653219/40000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(27539040469/1000000000000:ℝ)) (B:=(332653219/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n114180 N d hb hSeed) (by norm_num)

private theorem n114188 : subboxRatio N d hb 8 ![12,12,12]≤(1016701822303/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(332653219/40000000000:ℝ)) (P:=(1016701822303/1000000000000:ℝ)) (n114187 N d hb hSeed) (by norm_num)

private theorem n114614 : subboxTail N d hb 12 ![12,12,14]≤(1047923221/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(10316989199/1000000000000:ℝ)) (B:=(1047923221/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n111123 N d hb hSeed) (by norm_num)

private theorem n114615 : subboxRatio N d hb 7 ![12,12,14]≤(207317705307/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(515248042913/500000000000:ℝ)) (P:=(207317705307/200000000000:ℝ)) (Y:=(1047923221/1000000000000:ℝ)) (E:=(10316989199/1000000000000:ℝ)) (C:=(19919033473/62500000000:ℝ)) (L:=(333977883/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n114182 N d hb hSeed) (n114614 N d hb hSeed) (n111123 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n114621 : subboxTail N d hb 12 ![12,12,16]≤(656379363/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(11989192751/1000000000000:ℝ)) (B:=(656379363/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n111464 N d hb hSeed) (by norm_num)

private theorem n114622 : subboxRatio N d hb 8 ![12,12,14]≤(1020630707239/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1016701822303/1000000000000:ℝ)) (P:=(1020630707239/1000000000000:ℝ)) (Y:=(656379363/500000000000:ℝ)) (E:=(11989192751/1000000000000:ℝ)) (C:=(66180109489/200000000000:ℝ)) (L:=(434392581/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n114188 N d hb hSeed) (n114621 N d hb hSeed) (n111464 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n114624 : subboxTail N d hb 8 ![12,12,14]≤(412658059/40000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1020630707239/1000000000000:ℝ)) (E:=(412658059/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n114622 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n114959 : subboxRatio N d hb 8 ![12,12,16]≤(511986746681/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1016701822303/1000000000000:ℝ)) (P:=(511986746681/500000000000:ℝ)) (Y:=(656379363/500000000000:ℝ)) (E:=(11989192751/1000000000000:ℝ)) (C:=(1094951723/10000000000:ℝ)) (L:=(71870371/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n114188 N d hb hSeed) (n114621 N d hb hSeed) (n111464 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n114962 : subboxTail N d hb 8 ![12,12,16]≤(11988469457/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(511986746681/500000000000:ℝ)) (E:=(11988469457/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n114959 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n114969 : subboxTail N d hb 11 ![12,12,16]≤(1140959289/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=11) (Y:=(11988469457/1000000000000:ℝ)) (B:=(1140959289/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n114962 N d hb hSeed) (by norm_num)

private theorem n115064 : subboxTail N d hb 12 ![12,14,14]≤(90332097/62500000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(11022528097/500000000000:ℝ)) (B:=(90332097/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n111572 N d hb hSeed) (by norm_num)

private theorem n115065 : subboxRatio N d hb 7 ![12,14,14]≤(1044066672599/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=10) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(207317705307/200000000000:ℝ)) (P:=(1044066672599/1000000000000:ℝ)) (Y:=(90332097/62500000000:ℝ)) (E:=(4298349537/1000000000000:ℝ)) (C:=(42031061561/125000000000:ℝ)) (L:=(485984503/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n114615 N d hb hSeed) (n115064 N d hb hSeed) (n111584 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n115070 : subboxTail N d hb 7 ![12,14,14]≤(2755505397/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1044066672599/1000000000000:ℝ)) (E:=(2755505397/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n115065 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n115416 : subboxTail N d hb 12 ![14,14,14]≤(1001939321/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(416784621/15625000000:ℝ)) (B:=(1001939321/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n111927 N d hb hSeed) (by norm_num)

private theorem n115417 : subboxRatio N d hb 7 ![14,14,14]≤(26332677497/25000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1044066672599/1000000000000:ℝ)) (P:=(26332677497/25000000000:ℝ)) (Y:=(1001939321/500000000000:ℝ)) (E:=(416784621/15625000000:ℝ)) (C:=(177534150801/500000000000:ℝ)) (L:=(355756893/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n115065 N d hb hSeed) (n115416 N d hb hSeed) (n111927 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n115425 : subboxTail N d hb 7 ![14,14,14]≤(13336255943/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(26332677497/25000000000:ℝ)) (E:=(13336255943/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n115417 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n115426 : subboxTail N d hb 8 ![14,14,14]≤(3178673353/200000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(13336255943/500000000000:ℝ)) (B:=(3178673353/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n115425 N d hb hSeed) (by norm_num)

private theorem n115427 : subboxRatio N d hb 8 ![14,14,14]≤(516019666319/500000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(3178673353/200000000000:ℝ)) (P:=(516019666319/500000000000:ℝ)) (n115426 N d hb hSeed) (by norm_num)

private theorem n115675 : subboxTail N d hb 14 ![14,14,16]≤(474501407/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(4684511337/250000000000:ℝ)) (B:=(474501407/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n112180 N d hb hSeed) (by norm_num)

private theorem n115676 : subboxRatio N d hb 8 ![14,14,16]≤(207491921777/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(516019666319/500000000000:ℝ)) (P:=(207491921777/200000000000:ℝ)) (Y:=(474501407/500000000000:ℝ)) (E:=(4684511337/250000000000:ℝ)) (C:=(184991202673/500000000000:ℝ)) (L:=(351114343/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n115427 N d hb hSeed) (n115675 N d hb hSeed) (n112180 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n115678 : subboxTail N d hb 8 ![14,14,16]≤(18736379577/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(207491921777/200000000000:ℝ)) (E:=(18736379577/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n115676 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n115798 : subboxTail N d hb 14 ![14,16,16]≤(1253771521/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(21970456773/1000000000000:ℝ)) (B:=(1253771521/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n112306 N d hb hSeed) (by norm_num)

private theorem n115799 : subboxRatio N d hb 8 ![14,16,16]≤(1043914947477/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(207491921777/200000000000:ℝ)) (P:=(1043914947477/1000000000000:ℝ)) (Y:=(1253771521/1000000000000:ℝ)) (E:=(21970456773/1000000000000:ℝ)) (C:=(24062446923/62500000000:ℝ)) (L:=(48270097/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n115676 N d hb hSeed) (n115798 N d hb hSeed) (n112306 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n115804 : subboxTail N d hb 8 ![14,16,16]≤(2196807033/100000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1043914947477/1000000000000:ℝ)) (E:=(2196807033/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n115799 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n115926 : subboxTail N d hb 14 ![16,16,16]≤(416381549/250000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(12920672801/500000000000:ℝ)) (B:=(416381549/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n112437 N d hb hSeed) (by norm_num)

private theorem n115927 : subboxRatio N d hb 8 ![16,16,16]≤(1051641269883/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1043914947477/1000000000000:ℝ)) (P:=(1051641269883/1000000000000:ℝ)) (Y:=(416381549/250000000000:ℝ)) (E:=(1640111239/250000000000:ℝ)) (C:=(200469720817/500000000000:ℝ)) (L:=(667775143/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n115799 N d hb hSeed) (n115926 N d hb hSeed) (n112444 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n115935 : subboxTail N d hb 8 ![16,16,16]≤(12918936343/500000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1051641269883/1000000000000:ℝ)) (E:=(12918936343/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n115927 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n116068 : subboxTail N d hb 8 ![8,8,10]≤(1335589521/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(3994713483/250000000000:ℝ)) (B:=(1335589521/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n112573 N d hb hSeed) (by norm_num)

private theorem n116069 : subboxRatio N d hb 5 ![8,8,10]≤(257987387573/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(128040048799/125000000000:ℝ)) (P:=(257987387573/250000000000:ℝ)) (Y:=(1335589521/1000000000000:ℝ)) (E:=(3994713483/250000000000:ℝ)) (C:=(23896168051/125000000000:ℝ)) (L:=(255323773/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93279 N d hb hSeed) (n116068 N d hb hSeed) (n112573 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n116071 : subboxTail N d hb 5 ![8,8,10]≤(7989426943/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(257987387573/250000000000:ℝ)) (E:=(7989426943/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n116069 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n116194 : subboxTail N d hb 8 ![8,10,10]≤(419509931/200000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(21187033661/1000000000000:ℝ)) (B:=(419509931/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n112709 N d hb hSeed) (by norm_num)

private theorem n116195 : subboxRatio N d hb 5 ![8,10,10]≤(260588763221/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(257987387573/250000000000:ℝ)) (P:=(260588763221/250000000000:ℝ)) (Y:=(419509931/200000000000:ℝ)) (E:=(21187033661/1000000000000:ℝ)) (C:=(53501760309/250000000000:ℝ)) (L:=(89778079/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n116069 N d hb hSeed) (n116194 N d hb hSeed) (n112709 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n116198 : subboxTail N d hb 5 ![8,10,10]≤(2118703283/100000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(260588763221/250000000000:ℝ)) (E:=(2118703283/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n116195 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n116408 : subboxTail N d hb 8 ![10,10,10]≤(3355129627/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(1420817571/50000000000:ℝ)) (B:=(3355129627/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n112943 N d hb hSeed) (by norm_num)

private theorem n116409 : subboxRatio N d hb 5 ![10,10,10]≤(264196707703/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(260588763221/250000000000:ℝ)) (P:=(264196707703/250000000000:ℝ)) (Y:=(3355129627/1000000000000:ℝ)) (E:=(1420817571/50000000000:ℝ)) (C:=(120336487397/500000000000:ℝ)) (L:=(201872257/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n116195 N d hb hSeed) (n116408 N d hb hSeed) (n112943 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n116413 : subboxTail N d hb 5 ![10,10,10]≤(7104085691/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(264196707703/250000000000:ℝ)) (E:=(7104085691/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n116409 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n116414 : subboxTail N d hb 6 ![10,10,10]≤(1742576417/125000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(7104085691/250000000000:ℝ)) (B:=(1742576417/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n116413 N d hb hSeed) (by norm_num)

private theorem n116415 : subboxRatio N d hb 6 ![10,10,10]≤(1028075563317/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(1742576417/125000000000:ℝ)) (P:=(1028075563317/1000000000000:ℝ)) (n116414 N d hb hSeed) (by norm_num)

private theorem n116739 : subboxTail N d hb 10 ![10,10,12]≤(29403561/25000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(1746931809/100000000000:ℝ)) (B:=(29403561/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n113290 N d hb hSeed) (by norm_num)

private theorem n116740 : subboxRatio N d hb 6 ![10,10,12]≤(517463976921/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1028075563317/1000000000000:ℝ)) (P:=(517463976921/500000000000:ℝ)) (Y:=(29403561/25000000000:ℝ)) (E:=(1746931809/100000000000:ℝ)) (C:=(259472887191/1000000000000:ℝ)) (L:=(152588537/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n116415 N d hb hSeed) (n116739 N d hb hSeed) (n113290 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n116742 : subboxTail N d hb 6 ![10,10,12]≤(436732663/25000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(517463976921/500000000000:ℝ)) (E:=(436732663/25000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n116740 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n117095 : subboxTail N d hb 10 ![10,12,12]≤(1708911189/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(10929535379/500000000000:ℝ)) (B:=(1708911189/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n113670 N d hb hSeed) (by norm_num)

private theorem n117096 : subboxRatio N d hb 6 ![10,12,12]≤(1043697206929/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(517463976921/500000000000:ℝ)) (P:=(1043697206929/1000000000000:ℝ)) (Y:=(1708911189/1000000000000:ℝ)) (E:=(10929535379/500000000000:ℝ)) (C:=(279604333879/1000000000000:ℝ)) (L:=(238909487/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n116740 N d hb hSeed) (n117095 N d hb hSeed) (n113670 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n117100 : subboxTail N d hb 6 ![10,12,12]≤(5464760779/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1043697206929/1000000000000:ℝ)) (E:=(5464760779/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n117096 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n117581 : subboxTail N d hb 10 ![12,12,12]≤(313924121/125000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(27539040469/1000000000000:ℝ)) (B:=(313924121/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n114180 N d hb hSeed) (by norm_num)

private theorem n117582 : subboxRatio N d hb 6 ![12,12,12]≤(527518101077/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1043697206929/1000000000000:ℝ)) (P:=(527518101077/500000000000:ℝ)) (Y:=(313924121/125000000000:ℝ)) (E:=(27539040469/1000000000000:ℝ)) (C:=(301983305663/1000000000000:ℝ)) (L:=(606719/800000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n117096 N d hb hSeed) (n117581 N d hb hSeed) (n114180 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n117588 : subboxTail N d hb 6 ![12,12,12]≤(5507794133/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(527518101077/500000000000:ℝ)) (E:=(5507794133/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n117582 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n117589 : subboxTail N d hb 7 ![12,12,12]≤(378337157/25000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(5507794133/200000000000:ℝ)) (B:=(378337157/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n117588 N d hb hSeed) (by norm_num)

private theorem n117590 : subboxRatio N d hb 7 ![12,12,12]≤(1030495994967/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(378337157/25000000000:ℝ)) (P:=(1030495994967/1000000000000:ℝ)) (n117589 N d hb hSeed) (by norm_num)

private theorem n117595 : subboxTail N d hb 8 ![12,12,12]≤(8316302369/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(5507794133/200000000000:ℝ)) (B:=(8316302369/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n117588 N d hb hSeed) (by norm_num)

private theorem n117596 : subboxRatio N d hb 8 ![12,12,12]≤(127087720703/125000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(8316302369/1000000000000:ℝ)) (P:=(127087720703/125000000000:ℝ)) (n117595 N d hb hSeed) (by norm_num)

private theorem n118000 : subboxTail N d hb 12 ![12,12,14]≤(209568259/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(412658059/40000000000:ℝ)) (B:=(209568259/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n114624 N d hb hSeed) (by norm_num)

private theorem n118001 : subboxRatio N d hb 7 ![12,12,14]≤(518294176249/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1030495994967/1000000000000:ℝ)) (P:=(518294176249/500000000000:ℝ)) (Y:=(209568259/200000000000:ℝ)) (E:=(412658059/40000000000:ℝ)) (C:=(15935019137/50000000000:ℝ)) (L:=(333947421/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n117590 N d hb hSeed) (n118000 N d hb hSeed) (n114624 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n118007 : subboxTail N d hb 12 ![12,12,16]≤(328159983/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(11988469457/1000000000000:ℝ)) (B:=(328159983/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n114962 N d hb hSeed) (by norm_num)

private theorem n118008 : subboxRatio N d hb 8 ![12,12,14]≤(1020630546377/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(127087720703/125000000000:ℝ)) (P:=(1020630546377/1000000000000:ℝ)) (Y:=(328159983/250000000000:ℝ)) (E:=(1140959289/500000000000:ℝ)) (C:=(41361944587/125000000000:ℝ)) (L:=(434346721/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n117596 N d hb hSeed) (n118007 N d hb hSeed) (n114969 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n118010 : subboxTail N d hb 8 ![12,12,14]≤(5158185509/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1020630546377/1000000000000:ℝ)) (E:=(5158185509/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n118008 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n118340 : subboxRatio N d hb 8 ![12,12,16]≤(1023973273029/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(127087720703/125000000000:ℝ)) (P:=(1023973273029/1000000000000:ℝ)) (Y:=(328159983/250000000000:ℝ)) (E:=(1140959289/500000000000:ℝ)) (C:=(54745934721/500000000000:ℝ)) (L:=(718617/5000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n117596 N d hb hSeed) (n118007 N d hb hSeed) (n114969 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n118343 : subboxTail N d hb 8 ![12,12,16]≤(11988359243/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1023973273029/1000000000000:ℝ)) (E:=(11988359243/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n118340 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n118445 : subboxTail N d hb 12 ![12,14,14]≤(1445199699/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(2755505397/125000000000:ℝ)) (B:=(1445199699/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n115070 N d hb hSeed) (by norm_num)

private theorem n118446 : subboxRatio N d hb 7 ![12,14,14]≤(1044066376219/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(518294176249/500000000000:ℝ)) (P:=(1044066376219/1000000000000:ℝ)) (Y:=(1445199699/1000000000000:ℝ)) (E:=(2755505397/125000000000:ℝ)) (C:=(168122038843/500000000000:ℝ)) (L:=(485939839/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n118001 N d hb hSeed) (n118445 N d hb hSeed) (n115070 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n118451 : subboxTail N d hb 7 ![12,14,14]≤(2204389477/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1044066376219/1000000000000:ℝ)) (E:=(2204389477/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n118446 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n118460 : subboxTail N d hb 9 ![12,14,14]≤(7412114807/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=9) (Y:=(2204389477/100000000000:ℝ)) (B:=(7412114807/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n118451 N d hb hSeed) (by norm_num)

private theorem n118797 : subboxTail N d hb 12 ![14,14,14]≤(125228701/62500000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(13336255943/500000000000:ℝ)) (B:=(125228701/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n115425 N d hb hSeed) (by norm_num)

private theorem n118798 : subboxRatio N d hb 7 ![14,14,14]≤(263326644403/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1044066376219/1000000000000:ℝ)) (P:=(263326644403/250000000000:ℝ)) (Y:=(125228701/62500000000:ℝ)) (E:=(13336255943/500000000000:ℝ)) (C:=(177530910619/500000000000:ℝ)) (L:=(71142289/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n118446 N d hb hSeed) (n118797 N d hb hSeed) (n115425 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n118806 : subboxTail N d hb 7 ![14,14,14]≤(13336125097/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(263326644403/250000000000:ℝ)) (E:=(13336125097/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n118798 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n118807 : subboxTail N d hb 8 ![14,14,14]≤(7946594277/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(13336125097/500000000000:ℝ)) (B:=(7946594277/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n118806 N d hb hSeed) (by norm_num)

private theorem n118808 : subboxRatio N d hb 8 ![14,14,14]≤(1032038970551/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(7946594277/500000000000:ℝ)) (P:=(1032038970551/1000000000000:ℝ)) (n118807 N d hb hSeed) (by norm_num)

private theorem n119056 : subboxTail N d hb 14 ![14,14,16]≤(948855181/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(18736379577/1000000000000:ℝ)) (B:=(948855181/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n115678 N d hb hSeed) (by norm_num)

private theorem n119057 : subboxRatio N d hb 8 ![14,14,16]≤(1037459082759/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1032038970551/1000000000000:ℝ)) (P:=(1037459082759/1000000000000:ℝ)) (Y:=(948855181/1000000000000:ℝ)) (E:=(18736379577/1000000000000:ℝ)) (C:=(92493545589/250000000000:ℝ)) (L:=(351051919/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n118808 N d hb hSeed) (n119056 N d hb hSeed) (n115678 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n119059 : subboxTail N d hb 8 ![14,14,16]≤(18736116237/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1037459082759/1000000000000:ℝ)) (E:=(18736116237/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n119057 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n119072 : subboxTail N d hb 13 ![14,14,16]≤(779963553/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=13) (Y:=(18736116237/1000000000000:ℝ)) (B:=(779963553/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n119059 N d hb hSeed) (by norm_num)

private theorem n119179 : subboxTail N d hb 14 ![14,16,16]≤(1253533207/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(2196807033/100000000000:ℝ)) (B:=(1253533207/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n115804 N d hb hSeed) (by norm_num)

private theorem n119180 : subboxRatio N d hb 8 ![14,16,16]≤(521957083947/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1037459082759/1000000000000:ℝ)) (P:=(521957083947/500000000000:ℝ)) (Y:=(1253533207/1000000000000:ℝ)) (E:=(2196807033/100000000000:ℝ)) (C:=(48123586963/125000000000:ℝ)) (L:=(241298057/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n119057 N d hb hSeed) (n119179 N d hb hSeed) (n115804 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n119185 : subboxTail N d hb 8 ![14,16,16]≤(10983839987/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(521957083947/500000000000:ℝ)) (E:=(10983839987/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n119180 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n119307 : subboxTail N d hb 14 ![16,16,16]≤(832567251/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(12918936343/500000000000:ℝ)) (B:=(832567251/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n115935 N d hb hSeed) (by norm_num)

private theorem n119308 : subboxRatio N d hb 8 ![16,16,16]≤(1051640090973/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(521957083947/500000000000:ℝ)) (P:=(1051640090973/1000000000000:ℝ)) (Y:=(832567251/500000000000:ℝ)) (E:=(12918936343/500000000000:ℝ)) (C:=(50115746243/125000000000:ℝ)) (L:=(133519133/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n119180 N d hb hSeed) (n119307 N d hb hSeed) (n115935 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n119316 : subboxTail N d hb 8 ![16,16,16]≤(25837282049/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1051640090973/1000000000000:ℝ)) (E:=(25837282049/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n119308 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n119449 : subboxTail N d hb 8 ![8,8,10]≤(267117903/200000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(7989426943/500000000000:ℝ)) (B:=(267117903/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n116071 N d hb hSeed) (by norm_num)

private theorem n119450 : subboxRatio N d hb 5 ![8,8,10]≤(515974775143/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(128040048799/125000000000:ℝ)) (P:=(515974775143/500000000000:ℝ)) (Y:=(267117903/200000000000:ℝ)) (E:=(7989426943/500000000000:ℝ)) (C:=(191169344203/1000000000000:ℝ)) (L:=(255323771/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93279 N d hb hSeed) (n119449 N d hb hSeed) (n116071 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n119452 : subboxTail N d hb 5 ![8,8,10]≤(15978853883/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(515974775143/500000000000:ℝ)) (E:=(15978853883/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n119450 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n119564 : subboxTail N d hb 8 ![8,10,10]≤(2097549523/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(2118703283/100000000000:ℝ)) (B:=(2097549523/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n116198 N d hb hSeed) (by norm_num)

private theorem n119565 : subboxRatio N d hb 5 ![8,10,10]≤(521177526371/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(515974775143/500000000000:ℝ)) (P:=(521177526371/500000000000:ℝ)) (Y:=(2097549523/1000000000000:ℝ)) (E:=(2118703283/100000000000:ℝ)) (C:=(214007037853/1000000000000:ℝ)) (L:=(11222259/25000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n119450 N d hb hSeed) (n119564 N d hb hSeed) (n116198 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n119568 : subboxTail N d hb 5 ![8,10,10]≤(21187032759/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(521177526371/500000000000:ℝ)) (E:=(21187032759/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n119565 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n119762 : subboxTail N d hb 8 ![10,10,10]≤(419390999/125000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(7104085691/250000000000:ℝ)) (B:=(419390999/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n116413 N d hb hSeed) (by norm_num)

private theorem n119763 : subboxRatio N d hb 5 ![10,10,10]≤(1056786828999/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(521177526371/500000000000:ℝ)) (P:=(1056786828999/1000000000000:ℝ)) (Y:=(419390999/125000000000:ℝ)) (E:=(7104085691/250000000000:ℝ)) (C:=(6016823637/25000000000:ℝ)) (L:=(100936067/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n119565 N d hb hSeed) (n119762 N d hb hSeed) (n116413 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n119767 : subboxTail N d hb 5 ![10,10,10]≤(5683268371/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1056786828999/1000000000000:ℝ)) (E:=(5683268371/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n119763 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n119768 : subboxTail N d hb 6 ![10,10,10]≤(13940610801/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(5683268371/200000000000:ℝ)) (B:=(13940610801/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n119767 N d hb hSeed) (by norm_num)

private theorem n119769 : subboxRatio N d hb 6 ![10,10,10]≤(128509445279/125000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(13940610801/1000000000000:ℝ)) (P:=(128509445279/125000000000:ℝ)) (n119768 N d hb hSeed) (by norm_num)

private theorem n120065 : subboxTail N d hb 10 ![10,10,12]≤(588070571/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(436732663/25000000000:ℝ)) (B:=(588070571/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n116742 N d hb hSeed) (by norm_num)

private theorem n120066 : subboxRatio N d hb 6 ![10,10,12]≤(1034927951339/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(128509445279/125000000000:ℝ)) (P:=(1034927951339/1000000000000:ℝ)) (Y:=(588070571/500000000000:ℝ)) (E:=(436732663/25000000000:ℝ)) (C:=(129736414969/500000000000:ℝ)) (L:=(30517667/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n119769 N d hb hSeed) (n120065 N d hb hSeed) (n116742 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n120068 : subboxTail N d hb 6 ![10,10,12]≤(17469305267/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(1034927951339/1000000000000:ℝ)) (E:=(17469305267/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n120066 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n120394 : subboxTail N d hb 10 ![10,12,12]≤(1708907587/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(5464760779/250000000000:ℝ)) (B:=(1708907587/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n117100 N d hb hSeed) (by norm_num)

private theorem n120395 : subboxRatio N d hb 6 ![10,12,12]≤(65231075041/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1034927951339/1000000000000:ℝ)) (P:=(65231075041/62500000000:ℝ)) (Y:=(1708907587/1000000000000:ℝ)) (E:=(5464760779/250000000000:ℝ)) (C:=(55920843199/200000000000:ℝ)) (L:=(238908883/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n120066 N d hb hSeed) (n120394 N d hb hSeed) (n117100 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n120399 : subboxTail N d hb 6 ![10,12,12]≤(874361599/40000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(65231075041/62500000000:ℝ)) (E:=(874361599/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n120395 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n120848 : subboxTail N d hb 10 ![12,12,12]≤(1255691179/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(5507794133/200000000000:ℝ)) (B:=(1255691179/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n117588 N d hb hSeed) (by norm_num)

private theorem n120849 : subboxRatio N d hb 6 ![12,12,12]≤(1055036185199/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(65231075041/62500000000:ℝ)) (P:=(1055036185199/1000000000000:ℝ)) (Y:=(1255691179/500000000000:ℝ)) (E:=(5507794133/200000000000:ℝ)) (C:=(301983050483/1000000000000:ℝ)) (L:=(151678981/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n120395 N d hb hSeed) (n120848 N d hb hSeed) (n117588 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n120855 : subboxTail N d hb 6 ![12,12,12]≤(3442370271/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1055036185199/1000000000000:ℝ)) (E:=(3442370271/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n120849 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n120856 : subboxTail N d hb 7 ![12,12,12]≤(118230319/7812500000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(3442370271/125000000000:ℝ)) (B:=(118230319/7812500000:ℝ)) (by decide) (by norm_num) (by norm_num) (n120855 N d hb hSeed) (by norm_num)

private theorem n120857 : subboxRatio N d hb 7 ![12,12,12]≤(1030495983907/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(118230319/7812500000:ℝ)) (P:=(1030495983907/1000000000000:ℝ)) (n120856 N d hb hSeed) (by norm_num)

private theorem n120862 : subboxTail N d hb 8 ![12,12,12]≤(8316298947/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(3442370271/125000000000:ℝ)) (B:=(8316298947/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n120855 N d hb hSeed) (by norm_num)

private theorem n120863 : subboxRatio N d hb 8 ![12,12,12]≤(1016701758723/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(8316298947/1000000000000:ℝ)) (P:=(1016701758723/1000000000000:ℝ)) (n120862 N d hb hSeed) (by norm_num)

private theorem n121243 : subboxTail N d hb 12 ![12,12,14]≤(1047829037/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(5158185509/500000000000:ℝ)) (B:=(1047829037/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n118010 N d hb hSeed) (by norm_num)

private theorem n121244 : subboxRatio N d hb 7 ![12,12,14]≤(129573541179/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1030495983907/1000000000000:ℝ)) (P:=(129573541179/125000000000:ℝ)) (Y:=(1047829037/1000000000000:ℝ)) (E:=(5158185509/500000000000:ℝ)) (C:=(318699761359/1000000000000:ℝ)) (L:=(20871429/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n120857 N d hb hSeed) (n121243 N d hb hSeed) (n118010 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n121250 : subboxTail N d hb 12 ![12,12,16]≤(1312621831/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(11988359243/1000000000000:ℝ)) (B:=(1312621831/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n118343 N d hb hSeed) (by norm_num)

private theorem n121251 : subboxRatio N d hb 8 ![12,12,14]≤(1020630523899/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1016701758723/1000000000000:ℝ)) (P:=(1020630523899/1000000000000:ℝ)) (Y:=(1312621831/1000000000000:ℝ)) (E:=(11988359243/1000000000000:ℝ)) (C:=(66178959229/200000000000:ℝ)) (L:=(434339733/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n120863 N d hb hSeed) (n121250 N d hb hSeed) (n118343 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n121253 : subboxTail N d hb 8 ![12,12,14]≤(412654391/40000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1020630523899/1000000000000:ℝ)) (E:=(412654391/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n121251 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n121561 : subboxRatio N d hb 8 ![12,12,16]≤(1023973241787/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1016701758723/1000000000000:ℝ)) (P:=(1023973241787/1000000000000:ℝ)) (Y:=(1312621831/1000000000000:ℝ)) (E:=(11988359243/1000000000000:ℝ)) (C:=(27372841529/250000000000:ℝ)) (L:=(143720757/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n120863 N d hb hSeed) (n121250 N d hb hSeed) (n118343 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n121564 : subboxTail N d hb 8 ![12,12,16]≤(187317869/15625000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1023973241787/1000000000000:ℝ)) (E:=(187317869/15625000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n121561 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n121661 : subboxTail N d hb 12 ![12,14,14]≤(72259151/50000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(2204389477/100000000000:ℝ)) (B:=(72259151/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n118451 N d hb hSeed) (by norm_num)

private theorem n121662 : subboxRatio N d hb 7 ![12,14,14]≤(208813267131/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=9) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(129573541179/125000000000:ℝ)) (P:=(208813267131/200000000000:ℝ)) (Y:=(72259151/50000000000:ℝ)) (E:=(7412114807/1000000000000:ℝ)) (C:=(336243430959/1000000000000:ℝ)) (L:=(485933297/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n121244 N d hb hSeed) (n121661 N d hb hSeed) (n118460 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n121667 : subboxTail N d hb 7 ![12,14,14]≤(11021937229/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(208813267131/200000000000:ℝ)) (E:=(11021937229/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n121662 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n122003 : subboxTail N d hb 12 ![14,14,14]≤(500906379/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(13336125097/500000000000:ℝ)) (B:=(500906379/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n118806 N d hb hSeed) (by norm_num)

private theorem n122004 : subboxRatio N d hb 7 ![14,14,14]≤(16457914113/15625000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(208813267131/200000000000:ℝ)) (P:=(16457914113/15625000000:ℝ)) (Y:=(500906379/250000000000:ℝ)) (E:=(13336125097/500000000000:ℝ)) (C:=(355060825927/1000000000000:ℝ)) (L:=(71140893/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n121662 N d hb hSeed) (n122003 N d hb hSeed) (n118806 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n122012 : subboxTail N d hb 7 ![14,14,14]≤(1066888517/40000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(16457914113/15625000000:ℝ)) (E:=(1066888517/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n122004 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n122013 : subboxTail N d hb 8 ![14,14,14]≤(7946581587/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(1066888517/40000000000:ℝ)) (B:=(7946581587/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n122012 N d hb hSeed) (by norm_num)

private theorem n122014 : subboxRatio N d hb 8 ![14,14,14]≤(129004864873/125000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(7946581587/500000000000:ℝ)) (P:=(129004864873/125000000000:ℝ)) (n122013 N d hb hSeed) (by norm_num)

private theorem n122260 : subboxTail N d hb 14 ![14,14,16]≤(948831843/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(18736116237/1000000000000:ℝ)) (B:=(948831843/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n119059 N d hb hSeed) (by norm_num)

private theorem n122261 : subboxRatio N d hb 8 ![14,14,16]≤(129682375763/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=13) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(129004864873/125000000000:ℝ)) (P:=(129682375763/125000000000:ℝ)) (Y:=(948831843/1000000000000:ℝ)) (E:=(779963553/500000000000:ℝ)) (C:=(184986441279/500000000000:ℝ)) (L:=(87760513/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n122014 N d hb hSeed) (n122260 N d hb hSeed) (n119072 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n122263 : subboxTail N d hb 8 ![14,14,16]≤(18736077869/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(129682375763/125000000000:ℝ)) (E:=(18736077869/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n122261 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n122383 : subboxTail N d hb 14 ![14,16,16]≤(1253494227/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(10983839987/500000000000:ℝ)) (B:=(1253494227/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n119185 N d hb hSeed) (by norm_num)

private theorem n122384 : subboxRatio N d hb 8 ![14,16,16]≤(130489256399/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(129682375763/125000000000:ℝ)) (P:=(130489256399/125000000000:ℝ)) (Y:=(1253494227/1000000000000:ℝ)) (E:=(10983839987/500000000000:ℝ)) (C:=(76997397087/200000000000:ℝ)) (L:=(482578963/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n122261 N d hb hSeed) (n122383 N d hb hSeed) (n119185 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n122389 : subboxTail N d hb 8 ![14,16,16]≤(21967621539/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(130489256399/125000000000:ℝ)) (E:=(21967621539/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n122384 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n122511 : subboxTail N d hb 14 ![16,16,16]≤(1665067891/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(25837282049/1000000000000:ℝ)) (B:=(1665067891/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n119316 N d hb hSeed) (by norm_num)

private theorem n122512 : subboxRatio N d hb 8 ![16,16,16]≤(1051639908763/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(130489256399/125000000000:ℝ)) (P:=(1051639908763/1000000000000:ℝ)) (Y:=(1665067891/1000000000000:ℝ)) (E:=(25837282049/1000000000000:ℝ)) (C:=(400923678717/1000000000000:ℝ)) (L:=(83445643/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n122384 N d hb hSeed) (n122511 N d hb hSeed) (n119316 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n122520 : subboxTail N d hb 8 ![16,16,16]≤(12918595381/500000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1051639908763/1000000000000:ℝ)) (E:=(12918595381/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n122512 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n122653 : subboxTail N d hb 8 ![8,8,10]≤(667794757/500000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(15978853883/1000000000000:ℝ)) (B:=(667794757/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n119452 N d hb hSeed) (by norm_num)

private theorem n122654 : subboxRatio N d hb 5 ![8,8,10]≤(206389910057/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(128040048799/125000000000:ℝ)) (P:=(206389910057/200000000000:ℝ)) (Y:=(667794757/500000000000:ℝ)) (E:=(15978853883/1000000000000:ℝ)) (C:=(191169344131/1000000000000:ℝ)) (L:=(255323771/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n93279 N d hb hSeed) (n122653 N d hb hSeed) (n119452 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n122755 : subboxTail N d hb 8 ![8,10,10]≤(262193689/125000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(21187032759/1000000000000:ℝ)) (B:=(262193689/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n119568 N d hb hSeed) (by norm_num)

private theorem n122756 : subboxRatio N d hb 5 ![8,10,10]≤(1042355052729/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(206389910057/200000000000:ℝ)) (P:=(1042355052729/1000000000000:ℝ)) (Y:=(262193689/125000000000:ℝ)) (E:=(21187032759/1000000000000:ℝ)) (C:=(214007037583/1000000000000:ℝ)) (L:=(448890357/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n122654 N d hb hSeed) (n122755 N d hb hSeed) (n119568 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n122931 : subboxTail N d hb 8 ![10,10,10]≤(167756391/50000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(5683268371/200000000000:ℝ)) (B:=(167756391/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n119767 N d hb hSeed) (by norm_num)

private theorem n122932 : subboxRatio N d hb 5 ![10,10,10]≤(1056786828811/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1042355052729/1000000000000:ℝ)) (P:=(1056786828811/1000000000000:ℝ)) (Y:=(167756391/50000000000:ℝ)) (E:=(5683268371/200000000000:ℝ)) (C:=(240672942387/1000000000000:ℝ)) (L:=(201872121/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n122756 N d hb hSeed) (n122931 N d hb hSeed) (n119767 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n122936 : subboxTail N d hb 5 ![10,10,10]≤(28416341761/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1056786828811/1000000000000:ℝ)) (E:=(28416341761/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n122932 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n122937 : subboxTail N d hb 6 ![10,10,10]≤(2788122149/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(28416341761/1000000000000:ℝ)) (B:=(2788122149/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n122936 N d hb hSeed) (by norm_num)

private theorem n122938 : subboxRatio N d hb 6 ![10,10,10]≤(514037781059/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(2788122149/200000000000:ℝ)) (P:=(514037781059/500000000000:ℝ)) (n122937 N d hb hSeed) (by norm_num)

private theorem n123203 : subboxTail N d hb 10 ![10,10,12]≤(1176141001/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(17469305267/1000000000000:ℝ)) (B:=(1176141001/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n120068 N d hb hSeed) (by norm_num)

private theorem n123204 : subboxRatio N d hb 6 ![10,10,12]≤(32341498471/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(514037781059/500000000000:ℝ)) (P:=(32341498471/31250000000:ℝ)) (Y:=(1176141001/1000000000000:ℝ)) (E:=(17469305267/1000000000000:ℝ)) (C:=(25947282369/100000000000:ℝ)) (L:=(152588313/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n122938 N d hb hSeed) (n123203 N d hb hSeed) (n120068 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n123206 : subboxTail N d hb 6 ![10,10,12]≤(8734652567/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(32341498471/31250000000:ℝ)) (E:=(8734652567/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n123204 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n123504 : subboxTail N d hb 10 ![10,12,12]≤(854453589/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(874361599/40000000000:ℝ)) (B:=(854453589/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n120399 N d hb hSeed) (by norm_num)

private theorem n123505 : subboxRatio N d hb 6 ![10,12,12]≤(521848599983/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(32341498471/31250000000:ℝ)) (P:=(521848599983/500000000000:ℝ)) (Y:=(854453589/500000000000:ℝ)) (E:=(874361599/40000000000:ℝ)) (C:=(2184407833/7812500000:ℝ)) (L:=(119454407/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n123204 N d hb hSeed) (n123504 N d hb hSeed) (n120399 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n123509 : subboxTail N d hb 6 ![10,12,12]≤(21859039629/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(521848599983/500000000000:ℝ)) (E:=(21859039629/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n123505 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n123922 : subboxTail N d hb 10 ![12,12,12]≤(2511381067/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(3442370271/125000000000:ℝ)) (B:=(2511381067/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n120855 N d hb hSeed) (by norm_num)

private theorem n123923 : subboxRatio N d hb 6 ![12,12,12]≤(42201447329/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(521848599983/500000000000:ℝ)) (P:=(42201447329/40000000000:ℝ)) (Y:=(2511381067/1000000000000:ℝ)) (E:=(3442370271/125000000000:ℝ)) (C:=(75495754863/250000000000:ℝ)) (L:=(758394437/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n123505 N d hb hSeed) (n123922 N d hb hSeed) (n120855 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n123929 : subboxTail N d hb 6 ![12,12,12]≤(27538961179/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(42201447329/40000000000:ℝ)) (E:=(27538961179/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n123923 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n123930 : subboxTail N d hb 7 ![12,12,12]≤(7566740099/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(27538961179/1000000000000:ℝ)) (B:=(7566740099/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n123929 N d hb hSeed) (by norm_num)

private theorem n123931 : subboxRatio N d hb 7 ![12,12,12]≤(1030495982619/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(7566740099/500000000000:ℝ)) (P:=(1030495982619/1000000000000:ℝ)) (n123930 N d hb hSeed) (by norm_num)

private theorem n123936 : subboxTail N d hb 8 ![12,12,12]≤(8316298549/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(27538961179/1000000000000:ℝ)) (B:=(8316298549/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n123929 N d hb hSeed) (by norm_num)

private theorem n123937 : subboxRatio N d hb 8 ![12,12,12]≤(6354385987/6250000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(8316298549/1000000000000:ℝ)) (P:=(6354385987/6250000000:ℝ)) (n123936 N d hb hSeed) (by norm_num)

private theorem n124297 : subboxTail N d hb 12 ![12,12,14]≤(261956831/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(412654391/40000000000:ℝ)) (B:=(261956831/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n121253 N d hb hSeed) (by norm_num)

private theorem n124298 : subboxRatio N d hb 7 ![12,12,14]≤(1036588326511/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1030495982619/1000000000000:ℝ)) (P:=(1036588326511/1000000000000:ℝ)) (Y:=(261956831/250000000000:ℝ)) (E:=(412654391/40000000000:ℝ)) (C:=(63739934903/200000000000:ℝ)) (L:=(333942227/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n123931 N d hb hSeed) (n124297 N d hb hSeed) (n121253 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n124304 : subboxTail N d hb 12 ![12,12,16]≤(5127419/3906250000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(187317869/15625000000:ℝ)) (B:=(5127419/3906250000:ℝ)) (by decide) (by norm_num) (by norm_num) (n121564 N d hb hSeed) (by norm_num)

private theorem n124305 : subboxRatio N d hb 8 ![12,12,14]≤(1020630520917/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(6354385987/6250000000:ℝ)) (P:=(1020630520917/1000000000000:ℝ)) (Y:=(5127419/3906250000:ℝ)) (E:=(187317869/15625000000:ℝ)) (C:=(165447344127/500000000000:ℝ)) (L:=(217169371/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n123937 N d hb hSeed) (n124304 N d hb hSeed) (n121564 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n124307 : subboxTail N d hb 8 ![12,12,14]≤(2579089571/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1020630520917/1000000000000:ℝ)) (E:=(2579089571/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n124305 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n124597 : subboxRatio N d hb 8 ![12,12,16]≤(127996654699/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(6354385987/6250000000:ℝ)) (P:=(127996654699/125000000000:ℝ)) (Y:=(5127419/3906250000:ℝ)) (E:=(187317869/15625000000:ℝ)) (C:=(21898258943/200000000000:ℝ)) (L:=(71860191/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n123937 N d hb hSeed) (n124304 N d hb hSeed) (n121564 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n124600 : subboxTail N d hb 8 ![12,12,16]≤(11988341517/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(127996654699/125000000000:ℝ)) (E:=(11988341517/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n124597 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n124695 : subboxTail N d hb 12 ![12,14,14]≤(1445180737/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(11021937229/500000000000:ℝ)) (B:=(1445180737/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n121667 N d hb hSeed) (by norm_num)

private theorem n124696 : subboxRatio N d hb 7 ![12,14,14]≤(52203316519/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1036588326511/1000000000000:ℝ)) (P:=(52203316519/50000000000:ℝ)) (Y:=(1445180737/1000000000000:ℝ)) (E:=(11021937229/500000000000:ℝ)) (C:=(16812167119/50000000000:ℝ)) (L:=(485932401/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n124298 N d hb hSeed) (n124695 N d hb hSeed) (n121667 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n124701 : subboxTail N d hb 7 ![12,14,14]≤(22043871817/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(52203316519/50000000000:ℝ)) (E:=(22043871817/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n124696 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n125022 : subboxTail N d hb 12 ![14,14,14]≤(2003620717/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(1066888517/40000000000:ℝ)) (B:=(2003620717/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n122012 N d hb hSeed) (by norm_num)

private theorem n125023 : subboxRatio N d hb 7 ![14,14,14]≤(1053306493231/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(52203316519/50000000000:ℝ)) (P:=(1053306493231/1000000000000:ℝ)) (Y:=(2003620717/1000000000000:ℝ)) (E:=(1066888517/40000000000:ℝ)) (C:=(177530342103/500000000000:ℝ)) (L:=(355703471/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n124696 N d hb hSeed) (n125022 N d hb hSeed) (n122012 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n125031 : subboxTail N d hb 7 ![14,14,14]≤(13336103957/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1053306493231/1000000000000:ℝ)) (E:=(13336103957/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n125023 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n125032 : subboxTail N d hb 8 ![14,14,14]≤(15893159761/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(13336103957/500000000000:ℝ)) (B:=(15893159761/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n125031 N d hb hSeed) (by norm_num)

private theorem n125033 : subboxRatio N d hb 8 ![14,14,14]≤(20640778241/20000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(15893159761/1000000000000:ℝ)) (P:=(20640778241/20000000000:ℝ)) (n125032 N d hb hSeed) (by norm_num)

private theorem n125272 : subboxTail N d hb 14 ![14,14,16]≤(948828443/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(18736077869/1000000000000:ℝ)) (B:=(948828443/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n122263 N d hb hSeed) (by norm_num)

private theorem n125273 : subboxRatio N d hb 8 ![14,14,16]≤(518729497801/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(20640778241/20000000000:ℝ)) (P:=(518729497801/500000000000:ℝ)) (Y:=(948828443/1000000000000:ℝ)) (E:=(18736077869/1000000000000:ℝ)) (C:=(92493173251/250000000000:ℝ)) (L:=(175520307/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n125033 N d hb hSeed) (n125272 N d hb hSeed) (n122263 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n125275 : subboxTail N d hb 8 ![14,14,16]≤(4684018153/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(518729497801/500000000000:ℝ)) (E:=(4684018153/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n125273 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n125391 : subboxTail N d hb 14 ![14,16,16]≤(156686049/125000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(21967621539/1000000000000:ℝ)) (B:=(156686049/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n122389 N d hb hSeed) (by norm_num)

private theorem n125392 : subboxRatio N d hb 8 ![14,16,16]≤(26097850871/25000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(518729497801/500000000000:ℝ)) (P:=(26097850871/25000000000:ℝ)) (Y:=(156686049/125000000000:ℝ)) (E:=(21967621539/1000000000000:ℝ)) (C:=(192493364713/500000000000:ℝ)) (L:=(120644099/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n125273 N d hb hSeed) (n125391 N d hb hSeed) (n122389 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n125397 : subboxTail N d hb 8 ![14,16,16]≤(21967613351/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(26097850871/25000000000:ℝ)) (E:=(21967613351/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n125392 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n125515 : subboxTail N d hb 14 ![16,16,16]≤(333011519/200000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(12918595381/500000000000:ℝ)) (B:=(333011519/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n122520 N d hb hSeed) (by norm_num)

private theorem n125516 : subboxRatio N d hb 8 ![16,16,16]≤(1051639882541/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(26097850871/25000000000:ℝ)) (P:=(1051639882541/1000000000000:ℝ)) (Y:=(333011519/200000000000:ℝ)) (E:=(12918595381/500000000000:ℝ)) (C:=(80184664903/200000000000:ℝ)) (L:=(333780213/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n125392 N d hb hSeed) (n125515 N d hb hSeed) (n122520 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n125524 : subboxTail N d hb 8 ![16,16,16]≤(3229647203/125000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1051639882541/1000000000000:ℝ)) (E:=(3229647203/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n125516 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n125531 : subboxTail N d hb 11 ![16,16,16]≤(819873757/125000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=11) (Y:=(3229647203/125000000000:ℝ)) (B:=(819873757/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n125524 N d hb hSeed) (by norm_num)

private theorem n125909 : subboxTail N d hb 8 ![10,10,10]≤(1677563901/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(28416341761/1000000000000:ℝ)) (B:=(1677563901/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n122936 N d hb hSeed) (by norm_num)

private theorem n125910 : subboxRatio N d hb 5 ![10,10,10]≤(1056786828793/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1042355052729/1000000000000:ℝ)) (P:=(1056786828793/1000000000000:ℝ)) (Y:=(1677563901/500000000000:ℝ)) (E:=(28416341761/1000000000000:ℝ)) (C:=(240672942057/1000000000000:ℝ)) (L:=(807488479/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n122756 N d hb hSeed) (n125909 N d hb hSeed) (n122936 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n125914 : subboxTail N d hb 5 ![10,10,10]≤(3552042719/125000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1056786828793/1000000000000:ℝ)) (E:=(3552042719/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n125910 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n125915 : subboxTail N d hb 6 ![10,10,10]≤(697030537/50000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(3552042719/125000000000:ℝ)) (B:=(697030537/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n125914 N d hb hSeed) (by norm_num)

private theorem n125916 : subboxRatio N d hb 6 ![10,10,10]≤(257018890527/250000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(697030537/50000000000:ℝ)) (P:=(257018890527/250000000000:ℝ)) (n125915 N d hb hSeed) (by norm_num)

private theorem n126155 : subboxTail N d hb 10 ![10,10,12]≤(588070493/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(8734652567/500000000000:ℝ)) (B:=(588070493/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n123206 N d hb hSeed) (by norm_num)

private theorem n126156 : subboxRatio N d hb 6 ![10,10,12]≤(517463975523/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(257018890527/250000000000:ℝ)) (P:=(517463975523/500000000000:ℝ)) (Y:=(588070493/500000000000:ℝ)) (E:=(8734652567/500000000000:ℝ)) (C:=(259472823023/1000000000000:ℝ)) (L:=(305176621/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n125916 N d hb hSeed) (n126155 N d hb hSeed) (n123206 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n126158 : subboxTail N d hb 6 ![10,10,12]≤(17469305121/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(517463975523/500000000000:ℝ)) (E:=(17469305121/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n126156 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n126414 : subboxTail N d hb 10 ![10,12,12]≤(1708907133/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(21859039629/1000000000000:ℝ)) (B:=(1708907133/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n123509 N d hb hSeed) (by norm_num)

private theorem n126415 : subboxRatio N d hb 6 ![10,12,12]≤(521848599947/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(517463975523/500000000000:ℝ)) (P:=(521848599947/500000000000:ℝ)) (Y:=(1708907133/1000000000000:ℝ)) (E:=(21859039629/1000000000000:ℝ)) (C:=(55920840231/200000000000:ℝ)) (L:=(477817613/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n126156 N d hb hSeed) (n126414 N d hb hSeed) (n123509 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n126419 : subboxTail N d hb 6 ![10,12,12]≤(21859039593/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(521848599947/500000000000:ℝ)) (E:=(21859039593/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n126415 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n126783 : subboxTail N d hb 10 ![12,12,12]≤(627845229/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(27538961179/1000000000000:ℝ)) (B:=(627845229/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n123929 N d hb hSeed) (by norm_num)

private theorem n126784 : subboxRatio N d hb 6 ![12,12,12]≤(211007236601/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(521848599947/500000000000:ℝ)) (P:=(211007236601/200000000000:ℝ)) (Y:=(627845229/250000000000:ℝ)) (E:=(27538961179/1000000000000:ℝ)) (C:=(75495753949/250000000000:ℝ)) (L:=(379197191/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n126415 N d hb hSeed) (n126783 N d hb hSeed) (n123929 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n126790 : subboxTail N d hb 6 ![12,12,12]≤(27538961069/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(211007236601/200000000000:ℝ)) (E:=(27538961069/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n126784 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n126791 : subboxTail N d hb 7 ![12,12,12]≤(15133480127/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(27538961069/1000000000000:ℝ)) (B:=(15133480127/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n126790 N d hb hSeed) (by norm_num)

private theorem n126792 : subboxRatio N d hb 7 ![12,12,12]≤(41219839299/40000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(15133480127/1000000000000:ℝ)) (P:=(41219839299/40000000000:ℝ)) (n126791 N d hb hSeed) (by norm_num)

private theorem n126797 : subboxTail N d hb 8 ![12,12,12]≤(1663259701/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(27538961069/1000000000000:ℝ)) (B:=(1663259701/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n126790 N d hb hSeed) (by norm_num)

private theorem n126798 : subboxRatio N d hb 8 ![12,12,12]≤(1016701757831/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(1663259701/200000000000:ℝ)) (P:=(1016701757831/1000000000000:ℝ)) (n126797 N d hb hSeed) (by norm_num)

private theorem n127122 : subboxTail N d hb 12 ![12,12,14]≤(1047827097/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(2579089571/250000000000:ℝ)) (B:=(1047827097/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n124307 N d hb hSeed) (by norm_num)

private theorem n127123 : subboxRatio N d hb 7 ![12,12,14]≤(259147081539/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(41219839299/40000000000:ℝ)) (P:=(259147081539/250000000000:ℝ)) (Y:=(1047827097/1000000000000:ℝ)) (E:=(2579089571/250000000000:ℝ)) (C:=(19918728939/62500000000:ℝ)) (L:=(166971071/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n126792 N d hb hSeed) (n127122 N d hb hSeed) (n124307 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n127129 : subboxTail N d hb 12 ![12,12,16]≤(32815473/25000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(11988341517/1000000000000:ℝ)) (B:=(32815473/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n124600 N d hb hSeed) (by norm_num)

private theorem n127130 : subboxRatio N d hb 8 ![12,12,14]≤(1020630520539/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1016701757831/1000000000000:ℝ)) (P:=(1020630520539/1000000000000:ℝ)) (Y:=(32815473/25000000000:ℝ)) (E:=(11988341517/1000000000000:ℝ)) (C:=(330894673863/1000000000000:ℝ)) (L:=(434338609/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n126798 N d hb hSeed) (n127129 N d hb hSeed) (n124600 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n127132 : subboxTail N d hb 8 ![12,12,14]≤(2063271619/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1020630520539/1000000000000:ℝ)) (E:=(2063271619/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n127130 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n127393 : subboxRatio N d hb 8 ![12,12,16]≤(204794647411/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1016701757831/1000000000000:ℝ)) (P:=(204794647411/200000000000:ℝ)) (Y:=(32815473/25000000000:ℝ)) (E:=(11988341517/1000000000000:ℝ)) (C:=(109491285191/1000000000000:ℝ)) (L:=(35930083/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n126798 N d hb hSeed) (n127129 N d hb hSeed) (n124600 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n127396 : subboxTail N d hb 8 ![12,12,16]≤(11988341249/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(204794647411/200000000000:ℝ)) (E:=(11988341249/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n127393 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n127479 : subboxTail N d hb 12 ![12,14,14]≤(36129511/25000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(22043871817/1000000000000:ℝ)) (B:=(36129511/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n124701 N d hb hSeed) (by norm_num)

private theorem n127480 : subboxRatio N d hb 7 ![12,14,14]≤(261016582431/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(259147081539/250000000000:ℝ)) (P:=(261016582431/250000000000:ℝ)) (Y:=(36129511/25000000000:ℝ)) (E:=(22043871817/1000000000000:ℝ)) (C:=(168121665427/500000000000:ℝ)) (L:=(121483071/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n127123 N d hb hSeed) (n127479 N d hb hSeed) (n124701 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n127485 : subboxTail N d hb 7 ![12,14,14]≤(86108873/3906250000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(261016582431/250000000000:ℝ)) (E:=(86108873/3906250000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n127480 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n127778 : subboxTail N d hb 12 ![14,14,14]≤(2003620071/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(13336103957/500000000000:ℝ)) (B:=(2003620071/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n125031 N d hb hSeed) (by norm_num)

private theorem n127779 : subboxRatio N d hb 7 ![14,14,14]≤(1053306491947/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(261016582431/250000000000:ℝ)) (P:=(1053306491947/1000000000000:ℝ)) (Y:=(2003620071/1000000000000:ℝ)) (E:=(13336103957/500000000000:ℝ)) (C:=(355060665097/1000000000000:ℝ)) (L:=(28456267/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n127480 N d hb hSeed) (n127778 N d hb hSeed) (n125031 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n127787 : subboxTail N d hb 7 ![14,14,14]≤(2667220727/100000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1053306491947/1000000000000:ℝ)) (E:=(2667220727/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n127779 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n127788 : subboxTail N d hb 8 ![14,14,14]≤(15893159323/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(2667220727/100000000000:ℝ)) (B:=(15893159323/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n127787 N d hb hSeed) (by norm_num)

private theorem n127789 : subboxRatio N d hb 8 ![14,14,14]≤(25800972779/25000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(15893159323/1000000000000:ℝ)) (P:=(25800972779/25000000000:ℝ)) (n127788 N d hb hSeed) (by norm_num)

private theorem n128012 : subboxTail N d hb 14 ![14,14,16]≤(948827977/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(4684018153/250000000000:ℝ)) (B:=(948827977/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n125275 N d hb hSeed) (by norm_num)

private theorem n128013 : subboxRatio N d hb 8 ![14,14,16]≤(129682374279/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(25800972779/25000000000:ℝ)) (P:=(129682374279/125000000000:ℝ)) (Y:=(948827977/1000000000000:ℝ)) (E:=(4684018153/250000000000:ℝ)) (C:=(184986333519/500000000000:ℝ)) (L:=(351040417/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n127789 N d hb hSeed) (n128012 N d hb hSeed) (n125275 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n128015 : subboxTail N d hb 8 ![14,14,16]≤(9368035963/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(129682374279/125000000000:ℝ)) (E:=(9368035963/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n128013 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n128125 : subboxTail N d hb 14 ![14,16,16]≤(626743787/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(21967613351/1000000000000:ℝ)) (B:=(626743787/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n125397 N d hb hSeed) (by norm_num)

private theorem n128126 : subboxRatio N d hb 8 ![14,16,16]≤(521957016333/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(129682374279/125000000000:ℝ)) (P:=(521957016333/500000000000:ℝ)) (Y:=(626743787/500000000000:ℝ)) (E:=(21967613351/1000000000000:ℝ)) (C:=(384986693513/1000000000000:ℝ)) (L:=(120644009/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n128013 N d hb hSeed) (n128125 N d hb hSeed) (n125397 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n128131 : subboxTail N d hb 8 ![14,16,16]≤(10983806131/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(521957016333/500000000000:ℝ)) (E:=(10983806131/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n128126 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n128240 : subboxTail N d hb 14 ![16,16,16]≤(832528057/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(3229647203/125000000000:ℝ)) (B:=(832528057/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n125524 N d hb hSeed) (by norm_num)

private theorem n128241 : subboxRatio N d hb 8 ![16,16,16]≤(1051639878973/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(521957016333/500000000000:ℝ)) (P:=(1051639878973/1000000000000:ℝ)) (Y:=(832528057/500000000000:ℝ)) (E:=(819873757/125000000000:ℝ)) (C:=(200461636827/500000000000:ℝ)) (L:=(166889937/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n128126 N d hb hSeed) (n128240 N d hb hSeed) (n125531 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n128249 : subboxTail N d hb 8 ![16,16,16]≤(25837175837/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1051639878973/1000000000000:ℝ)) (E:=(25837175837/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n128241 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n128843 : subboxTail N d hb 10 ![10,10,12]≤(235228197/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(17469305121/1000000000000:ℝ)) (B:=(235228197/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n126158 N d hb hSeed) (by norm_num)

private theorem n128844 : subboxRatio N d hb 6 ![10,10,12]≤(206985590209/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(257018890527/250000000000:ℝ)) (P:=(206985590209/200000000000:ℝ)) (Y:=(235228197/200000000000:ℝ)) (E:=(17469305121/1000000000000:ℝ)) (C:=(259472823009/1000000000000:ℝ)) (L:=(305176621/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n125916 N d hb hSeed) (n128843 N d hb hSeed) (n126158 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n129071 : subboxTail N d hb 10 ![10,12,12]≤(213613391/125000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(21859039593/1000000000000:ℝ)) (B:=(213613391/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n126419 N d hb hSeed) (by norm_num)

private theorem n129072 : subboxRatio N d hb 6 ![10,12,12]≤(1043697199887/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(206985590209/200000000000:ℝ)) (P:=(1043697199887/1000000000000:ℝ)) (Y:=(213613391/125000000000:ℝ)) (E:=(21859039593/1000000000000:ℝ)) (C:=(279604200977/1000000000000:ℝ)) (L:=(119454403/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n128844 N d hb hSeed) (n129071 N d hb hSeed) (n126419 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n129406 : subboxTail N d hb 10 ![12,12,12]≤(25113809/10000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(27538961069/1000000000000:ℝ)) (B:=(25113809/10000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n126790 N d hb hSeed) (by norm_num)

private theorem n129407 : subboxRatio N d hb 6 ![12,12,12]≤(527518091491/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1043697199887/1000000000000:ℝ)) (P:=(527518091491/500000000000:ℝ)) (Y:=(25113809/10000000000:ℝ)) (E:=(27538961069/1000000000000:ℝ)) (C:=(301983015437/1000000000000:ℝ)) (L:=(758394377/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n129072 N d hb hSeed) (n129406 N d hb hSeed) (n126790 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n129413 : subboxTail N d hb 6 ![12,12,12]≤(27538961057/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(527518091491/500000000000:ℝ)) (E:=(27538961057/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n129407 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n129414 : subboxTail N d hb 7 ![12,12,12]≤(378337003/25000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(27538961057/1000000000000:ℝ)) (B:=(378337003/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n129413 N d hb hSeed) (by norm_num)

private theorem n129415 : subboxRatio N d hb 7 ![12,12,12]≤(1030495982461/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(378337003/25000000000:ℝ)) (P:=(1030495982461/1000000000000:ℝ)) (n129414 N d hb hSeed) (by norm_num)

private theorem n129420 : subboxTail N d hb 8 ![12,12,12]≤(16632597/2000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(27538961057/1000000000000:ℝ)) (B:=(16632597/2000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n129413 N d hb hSeed) (by norm_num)

private theorem n129421 : subboxRatio N d hb 8 ![12,12,12]≤(1016701757821/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(16632597/2000000000:ℝ)) (P:=(1016701757821/1000000000000:ℝ)) (n129420 N d hb hSeed) (by norm_num)

private theorem n129711 : subboxTail N d hb 12 ![12,12,14]≤(261956767/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(2063271619/200000000000:ℝ)) (B:=(261956767/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n127132 N d hb hSeed) (by norm_num)

private theorem n129712 : subboxRatio N d hb 7 ![12,12,14]≤(259147081529/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1030495982461/1000000000000:ℝ)) (P:=(259147081529/250000000000:ℝ)) (Y:=(261956767/250000000000:ℝ)) (E:=(2063271619/200000000000:ℝ)) (C:=(159349830767/500000000000:ℝ)) (L:=(333942131/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n129415 N d hb hSeed) (n129711 N d hb hSeed) (n127132 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n129718 : subboxTail N d hb 12 ![12,12,16]≤(328154719/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(11988341249/1000000000000:ℝ)) (B:=(328154719/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n127396 N d hb hSeed) (by norm_num)

private theorem n129719 : subboxRatio N d hb 8 ![12,12,14]≤(1020630520493/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1016701757821/1000000000000:ℝ)) (P:=(1020630520493/1000000000000:ℝ)) (Y:=(328154719/250000000000:ℝ)) (E:=(11988341249/1000000000000:ℝ)) (C:=(20680917001/62500000000:ℝ)) (L:=(13573081/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n129421 N d hb hSeed) (n129718 N d hb hSeed) (n127396 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n129721 : subboxTail N d hb 8 ![12,12,14]≤(1289544759/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1020630520493/1000000000000:ℝ)) (E:=(1289544759/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n129719 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n129727 : subboxTail N d hb 11 ![12,12,14]≤(1856089059/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=11) (Y:=(1289544759/125000000000:ℝ)) (B:=(1856089059/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n129721 N d hb hSeed) (by norm_num)

private theorem n130039 : subboxTail N d hb 12 ![12,14,14]≤(1445180403/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(86108873/3906250000:ℝ)) (B:=(1445180403/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n127485 N d hb hSeed) (by norm_num)

private theorem n130040 : subboxRatio N d hb 7 ![12,14,14]≤(1044066329647/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(259147081529/250000000000:ℝ)) (P:=(1044066329647/1000000000000:ℝ)) (Y:=(1445180403/1000000000000:ℝ)) (E:=(86108873/3906250000:ℝ)) (C:=(336243329417/1000000000000:ℝ)) (L:=(48593227/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n129712 N d hb hSeed) (n130039 N d hb hSeed) (n127485 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n130045 : subboxTail N d hb 7 ![12,14,14]≤(440877429/20000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1044066329647/1000000000000:ℝ)) (E:=(440877429/20000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n130040 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n130319 : subboxTail N d hb 12 ![14,14,14]≤(2003619989/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(2667220727/100000000000:ℝ)) (B:=(2003619989/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n127787 N d hb hSeed) (by norm_num)

private theorem n130320 : subboxRatio N d hb 7 ![14,14,14]≤(65831655737/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1044066329647/1000000000000:ℝ)) (P:=(65831655737/62500000000:ℝ)) (Y:=(2003619989/1000000000000:ℝ)) (E:=(2667220727/100000000000:ℝ)) (C:=(177530331357/500000000000:ℝ)) (L:=(711406641/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n130040 N d hb hSeed) (n130319 N d hb hSeed) (n127787 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n130328 : subboxTail N d hb 7 ![14,14,14]≤(26672207193/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(65831655737/62500000000:ℝ)) (E:=(26672207193/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n130320 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n130329 : subboxTail N d hb 8 ![14,14,14]≤(1589315927/100000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(26672207193/1000000000000:ℝ)) (B:=(1589315927/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n130328 N d hb hSeed) (by norm_num)

private theorem n130330 : subboxRatio N d hb 8 ![14,14,14]≤(258009727763/250000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(1589315927/100000000000:ℝ)) (P:=(258009727763/250000000000:ℝ)) (n130329 N d hb hSeed) (by norm_num)

private theorem n130338 : subboxTail N d hb 9 ![14,14,14]≤(9470251553/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=9) (Y:=(26672207193/1000000000000:ℝ)) (B:=(9470251553/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n130328 N d hb hSeed) (by norm_num)

private theorem n130541 : subboxTail N d hb 14 ![14,14,16]≤(237206979/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(9368035963/500000000000:ℝ)) (B:=(237206979/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n128015 N d hb hSeed) (by norm_num)

private theorem n130542 : subboxRatio N d hb 8 ![14,14,16]≤(1037458994063/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(258009727763/250000000000:ℝ)) (P:=(1037458994063/1000000000000:ℝ)) (Y:=(237206979/250000000000:ℝ)) (E:=(9368035963/500000000000:ℝ)) (C:=(2959781309/8000000000:ℝ)) (L:=(351040391/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n130330 N d hb hSeed) (n130541 N d hb hSeed) (n128015 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n130544 : subboxTail N d hb 8 ![14,14,16]≤(9368035921/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1037458994063/1000000000000:ℝ)) (E:=(9368035921/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n130542 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n130648 : subboxTail N d hb 14 ![14,16,16]≤(250697493/200000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(10983806131/500000000000:ℝ)) (B:=(250697493/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n128131 N d hb hSeed) (by norm_num)

private theorem n130649 : subboxRatio N d hb 8 ![14,16,16]≤(130489254049/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1037458994063/1000000000000:ℝ)) (P:=(130489254049/125000000000:ℝ)) (Y:=(250697493/200000000000:ℝ)) (E:=(10983806131/500000000000:ℝ)) (C:=(76997337743/200000000000:ℝ)) (L:=(120643997/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n130542 N d hb hSeed) (n130648 N d hb hSeed) (n128131 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n130654 : subboxTail N d hb 8 ![14,16,16]≤(175740897/8000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(130489254049/125000000000:ℝ)) (E:=(175740897/8000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n130649 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n130755 : subboxTail N d hb 14 ![16,16,16]≤(208131989/125000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(25837175837/1000000000000:ℝ)) (B:=(208131989/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n128249 N d hb hSeed) (by norm_num)

private theorem n130756 : subboxRatio N d hb 8 ![16,16,16]≤(1051639878513/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(130489254049/125000000000:ℝ)) (P:=(1051639878513/1000000000000:ℝ)) (Y:=(208131989/125000000000:ℝ)) (E:=(25837175837/1000000000000:ℝ)) (C:=(50115408329/125000000000:ℝ)) (L:=(133511931/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n130649 N d hb hSeed) (n130755 N d hb hSeed) (n128249 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n130764 : subboxTail N d hb 8 ![16,16,16]≤(12918587803/500000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1051639878513/1000000000000:ℝ)) (E:=(12918587803/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n130756 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n131856 : subboxTail N d hb 10 ![12,12,12]≤(1255690449/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(27538961057/1000000000000:ℝ)) (B:=(1255690449/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n129413 N d hb hSeed) (by norm_num)

private theorem n131857 : subboxRatio N d hb 6 ![12,12,12]≤(52751809149/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1043697199887/1000000000000:ℝ)) (P:=(52751809149/50000000000:ℝ)) (Y:=(1255690449/500000000000:ℝ)) (E:=(27538961057/1000000000000:ℝ)) (C:=(301983015383/1000000000000:ℝ)) (L:=(94799297/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n129072 N d hb hSeed) (n131856 N d hb hSeed) (n129413 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n131862 : subboxTail N d hb 6 ![12,12,12]≤(860592533/31250000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(52751809149/50000000000:ℝ)) (E:=(860592533/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n131857 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n131863 : subboxTail N d hb 7 ![12,12,12]≤(15133480119/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(860592533/31250000000:ℝ)) (B:=(15133480119/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n131862 N d hb hSeed) (by norm_num)

private theorem n131864 : subboxRatio N d hb 7 ![12,12,12]≤(1030495982459/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(15133480119/1000000000000:ℝ)) (P:=(1030495982459/1000000000000:ℝ)) (n131863 N d hb hSeed) (by norm_num)

private theorem n132129 : subboxTail N d hb 12 ![12,12,14]≤(209565413/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(1289544759/125000000000:ℝ)) (B:=(209565413/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n129721 N d hb hSeed) (by norm_num)

private theorem n132130 : subboxRatio N d hb 7 ![12,12,14]≤(103658832611/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=11) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1030495982459/1000000000000:ℝ)) (P:=(103658832611/100000000000:ℝ)) (Y:=(209565413/200000000000:ℝ)) (E:=(1856089059/1000000000000:ℝ)) (C:=(79674915411/250000000000:ℝ)) (L:=(333942131/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n131864 N d hb hSeed) (n132129 N d hb hSeed) (n129727 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n132429 : subboxTail N d hb 12 ![12,14,14]≤(1445180399/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(440877429/20000000000:ℝ)) (B:=(1445180399/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n130045 N d hb hSeed) (by norm_num)

private theorem n132430 : subboxRatio N d hb 7 ![12,14,14]≤(1044066329637/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(103658832611/100000000000:ℝ)) (P:=(1044066329637/1000000000000:ℝ)) (Y:=(1445180399/1000000000000:ℝ)) (E:=(440877429/20000000000:ℝ)) (C:=(336243329277/1000000000000:ℝ)) (L:=(121483067/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n132130 N d hb hSeed) (n132429 N d hb hSeed) (n130045 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n132435 : subboxTail N d hb 7 ![12,14,14]≤(4408774289/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1044066329637/1000000000000:ℝ)) (E:=(4408774289/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n132430 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n132678 : subboxTail N d hb 12 ![14,14,14]≤(2003619979/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(26672207193/1000000000000:ℝ)) (B:=(2003619979/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n130328 N d hb hSeed) (by norm_num)

private theorem n132679 : subboxRatio N d hb 7 ![14,14,14]≤(263326622943/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=9) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1044066329637/1000000000000:ℝ)) (P:=(263326622943/250000000000:ℝ)) (Y:=(2003619979/1000000000000:ℝ)) (E:=(9470251553/1000000000000:ℝ)) (C:=(8876516561/25000000000:ℝ)) (L:=(711406637/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n132430 N d hb hSeed) (n132678 N d hb hSeed) (n130338 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n132687 : subboxTail N d hb 7 ![14,14,14]≤(13336103591/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(263326622943/250000000000:ℝ)) (E:=(13336103591/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n132679 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n132688 : subboxTail N d hb 8 ![14,14,14]≤(15893159263/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(13336103591/500000000000:ℝ)) (B:=(15893159263/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n132687 N d hb hSeed) (by norm_num)

private theorem n132689 : subboxRatio N d hb 8 ![14,14,14]≤(516019455519/500000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(15893159263/1000000000000:ℝ)) (P:=(516019455519/500000000000:ℝ)) (n132688 N d hb hSeed) (by norm_num)

private theorem n132883 : subboxTail N d hb 14 ![14,14,16]≤(948827909/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(9368035921/500000000000:ℝ)) (B:=(948827909/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n130544 N d hb hSeed) (by norm_num)

private theorem n132884 : subboxRatio N d hb 8 ![14,14,16]≤(1037458994041/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(516019455519/500000000000:ℝ)) (P:=(1037458994041/1000000000000:ℝ)) (Y:=(948827909/1000000000000:ℝ)) (E:=(9368035921/500000000000:ℝ)) (C:=(92493165817/250000000000:ℝ)) (L:=(87760097/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n132689 N d hb hSeed) (n132883 N d hb hSeed) (n130544 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n132886 : subboxTail N d hb 8 ![14,14,16]≤(18736071831/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1037458994041/1000000000000:ℝ)) (E:=(18736071831/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n132884 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n132982 : subboxTail N d hb 14 ![14,16,16]≤(313371863/250000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(175740897/8000000000:ℝ)) (B:=(313371863/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n130654 N d hb hSeed) (by norm_num)

private theorem n132983 : subboxRatio N d hb 8 ![14,16,16]≤(1043914032357/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1037458994041/1000000000000:ℝ)) (P:=(1043914032357/1000000000000:ℝ)) (Y:=(313371863/250000000000:ℝ)) (E:=(175740897/8000000000:ℝ)) (C:=(76997337637/200000000000:ℝ)) (L:=(241287991/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n132884 N d hb hSeed) (n132982 N d hb hSeed) (n130654 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n132988 : subboxTail N d hb 8 ![14,16,16]≤(5491903027/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1043914032357/1000000000000:ℝ)) (E:=(5491903027/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n132983 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n132997 : subboxTail N d hb 12 ![14,16,16]≤(406990517/125000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=12) (Y:=(5491903027/250000000000:ℝ)) (B:=(406990517/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n132988 N d hb hSeed) (by norm_num)

private theorem n133084 : subboxTail N d hb 14 ![16,16,16]≤(832527943/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(12918587803/500000000000:ℝ)) (B:=(832527943/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n130764 N d hb hSeed) (by norm_num)

private theorem n133085 : subboxRatio N d hb 8 ![16,16,16]≤(525819939227/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1043914032357/1000000000000:ℝ)) (P:=(525819939227/500000000000:ℝ)) (Y:=(832527943/500000000000:ℝ)) (E:=(12918587803/500000000000:ℝ)) (C:=(20046163287/50000000000:ℝ)) (L:=(667559643/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n132983 N d hb hSeed) (n133084 N d hb hSeed) (n130764 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n133093 : subboxTail N d hb 8 ![16,16,16]≤(25837175577/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(525819939227/500000000000:ℝ)) (E:=(25837175577/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n133085 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n134670 : subboxTail N d hb 12 ![12,14,14]≤(722590199/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(4408774289/200000000000:ℝ)) (B:=(722590199/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n132435 N d hb hSeed) (by norm_num)

private theorem n134671 : subboxRatio N d hb 7 ![12,14,14]≤(261016582409/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(103658832611/100000000000:ℝ)) (P:=(261016582409/250000000000:ℝ)) (Y:=(722590199/500000000000:ℝ)) (E:=(4408774289/200000000000:ℝ)) (C:=(168121664607/500000000000:ℝ)) (L:=(121483067/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n132130 N d hb hSeed) (n134670 N d hb hSeed) (n132435 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n134884 : subboxTail N d hb 12 ![14,14,14]≤(2003619977/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(13336103591/500000000000:ℝ)) (B:=(2003619977/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n132687 N d hb hSeed) (by norm_num)

private theorem n134885 : subboxRatio N d hb 7 ![14,14,14]≤(105330649177/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(261016582409/250000000000:ℝ)) (P:=(105330649177/100000000000:ℝ)) (Y:=(2003619977/1000000000000:ℝ)) (E:=(13336103591/500000000000:ℝ)) (C:=(88765165583/250000000000:ℝ)) (L:=(177851659/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n134671 N d hb hSeed) (n134884 N d hb hSeed) (n132687 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n134893 : subboxTail N d hb 7 ![14,14,14]≤(26672207181/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(105330649177/100000000000:ℝ)) (E:=(26672207181/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n134885 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n134894 : subboxTail N d hb 8 ![14,14,14]≤(7946579631/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(26672207181/1000000000000:ℝ)) (B:=(7946579631/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n134893 N d hb hSeed) (by norm_num)

private theorem n134895 : subboxRatio N d hb 8 ![14,14,14]≤(258009727759/250000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(7946579631/500000000000:ℝ)) (P:=(258009727759/250000000000:ℝ)) (n134894 N d hb hSeed) (by norm_num)

private theorem n135059 : subboxRatio N d hb 7 ![14,14,16]≤(530872415611/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(261016582409/250000000000:ℝ)) (P:=(530872415611/500000000000:ℝ)) (Y:=(2003619977/1000000000000:ℝ)) (E:=(26672207181/1000000000000:ℝ)) (C:=(6303403697/50000000000:ℝ)) (L:=(252592511/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n134671 N d hb hSeed) (n134884 N d hb hSeed) (n134893 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n135069 : subboxTail N d hb 14 ![14,14,16]≤(237206977/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(18736071831/1000000000000:ℝ)) (B:=(237206977/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n132886 N d hb hSeed) (by norm_num)

private theorem n135070 : subboxRatio N d hb 8 ![14,14,16]≤(518729497019/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(258009727759/250000000000:ℝ)) (P:=(518729497019/500000000000:ℝ)) (Y:=(237206977/250000000000:ℝ)) (E:=(18736071831/1000000000000:ℝ)) (C:=(36997266321/100000000000:ℝ)) (L:=(87760097/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n134895 N d hb hSeed) (n135069 N d hb hSeed) (n132886 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n135072 : subboxTail N d hb 8 ![14,14,16]≤(18736071829/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(518729497019/500000000000:ℝ)) (E:=(18736071829/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n135070 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n135151 : subboxRatio N d hb 7 ![14,16,16]≤(10716565113/10000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![7,14,16]) (c₂:=![14,14,16])
    (A:=(530872415611/500000000000:ℝ)) (P:=(10716565113/10000000000:ℝ)) (Y:=(237206977/250000000000:ℝ)) (E:=(18736071829/1000000000000:ℝ)) (C:=(369972663223/1000000000000:ℝ)) (L:=(87760097/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n135059 N d hb hSeed) (n135069 N d hb hSeed) (n135072 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n135161 : subboxTail N d hb 14 ![14,16,16]≤(25069749/20000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(5491903027/250000000000:ℝ)) (B:=(25069749/20000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n132988 N d hb hSeed) (by norm_num)

private theorem n135162 : subboxRatio N d hb 8 ![14,16,16]≤(1043914032351/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=12) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(518729497019/500000000000:ℝ)) (P:=(1043914032351/1000000000000:ℝ)) (Y:=(25069749/20000000000:ℝ)) (E:=(406990517/125000000000:ℝ)) (C:=(76997337631/200000000000:ℝ)) (L:=(241287991/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n135070 N d hb hSeed) (n135161 N d hb hSeed) (n132997 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n135167 : subboxTail N d hb 8 ![14,16,16]≤(4393522421/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1043914032351/1000000000000:ℝ)) (E:=(4393522421/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n135162 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n135174 : subboxTail N d hb 11 ![14,16,16]≤(1311871899/250000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=11) (Y:=(4393522421/200000000000:ℝ)) (B:=(1311871899/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n135167 N d hb hSeed) (by norm_num)

private theorem n135244 : subboxRatio N d hb 7 ![16,16,16]≤(1083331815287/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=11) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![7,16,16]) (c₂:=![14,16,16])
    (A:=(10716565113/10000000000:ℝ)) (P:=(1083331815287/1000000000000:ℝ)) (Y:=(25069749/20000000000:ℝ)) (E:=(1311871899/250000000000:ℝ)) (C:=(384986688143/1000000000000:ℝ)) (L:=(241287991/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n135151 N d hb hSeed) (n135161 N d hb hSeed) (n135174 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n135249 : subboxTail N d hb 14 ![16,16,16]≤(1665055883/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(25837175577/1000000000000:ℝ)) (B:=(1665055883/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n133093 N d hb hSeed) (by norm_num)

private theorem n135250 : subboxTail N d hb 7 ![16,16,16]≤(41698432033/1000000000000:ℝ) :=
  tail_R3_cap N d hb ![16,16,16] (t:=7) (P:=(1083331815287/1000000000000:ℝ)) (E:=(41698432033/1000000000000:ℝ)) (C:=(1665055883/1000000000000:ℝ)) (by norm_num) (by norm_num) (n135244 N d hb hSeed) (n135249 N d hb hSeed) (by norm_num)

private theorem n135254 : subboxRatio N d hb 8 ![16,16,16]≤(210327975689/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1043914032351/1000000000000:ℝ)) (P:=(210327975689/200000000000:ℝ)) (Y:=(1665055883/1000000000000:ℝ)) (E:=(25837175577/1000000000000:ℝ)) (C:=(400923265649/1000000000000:ℝ)) (L:=(333779821/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n135162 N d hb hSeed) (n135249 N d hb hSeed) (n133093 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n135262 : subboxTail N d hb 8 ![16,16,16]≤(6459293893/250000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(210327975689/200000000000:ℝ)) (E:=(6459293893/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n135254 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n139447 : subboxRatio N d hb 8 ![16,16,16]≤(525875745661/500000000000:ℝ) :=
  ratio_final_sharp N d hb ![16,16,16] (m:=7) (n:=8) (P:=(525875745661/500000000000:ℝ)) (Y:=(6459293893/250000000000:ℝ)) (E:=(41698432033/1000000000000:ℝ)) (C:=(4345427307/200000000000:ℝ)) (L:=(561367841/1000000000000:ℝ)) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n135262 N d hb hSeed) (n135250 N d hb hSeed) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem wide2_ratio : subboxRatio N d hb 8 ![16,16,16]≤(525875745661/500000000000:ℝ) :=
  n139447 N d hb hSeed

end TruthMines.Results.YangMills4DMassGap.SubboxThreshold
