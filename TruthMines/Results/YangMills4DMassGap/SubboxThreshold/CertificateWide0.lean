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
  (hSeed:subboxRatio N d hb 4 ![8,8,8]≤(530918273273/500000000000:ℝ))

include hSeed
private theorem n1 : subboxTail N d hb 4 ![8,8,8]≤(30947885919/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,8] (t:=4) (P:=(530918273273/500000000000:ℝ)) (E:=(30947885919/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2 : subboxTail N d hb 5 ![8,8,8]≤(12980419677/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,8] (s:=4) (t:=5) (Y:=(30947885919/1000000000000:ℝ)) (B:=(12980419677/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1 N d hb hSeed) (by norm_num)

private theorem n3 : subboxRatio N d hb 5 ![8,8,8]≤(1026129330649/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![8,8,8] (t:=5) (Y:=(12980419677/1000000000000:ℝ)) (P:=(1026129330649/1000000000000:ℝ)) (n2 N d hb hSeed) (by norm_num)

private theorem n86 : subboxTail N d hb 8 ![8,8,8]≤(957771643/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,8] (s:=4) (t:=8) (Y:=(30947885919/1000000000000:ℝ)) (B:=(957771643/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1 N d hb hSeed) (by norm_num)

private theorem n87 : subboxRatio N d hb 4 ![8,8,10]≤(134874120377/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![4,8,8]) (c₂:=![8,8,8])
    (A:=(530918273273/500000000000:ℝ)) (P:=(134874120377/125000000000:ℝ)) (Y:=(957771643/1000000000000:ℝ)) (E:=(30947885919/1000000000000:ℝ)) (C:=(35184022467/200000000000:ℝ)) (L:=(33698259/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hSeed) (n86 N d hb hSeed) (n1 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n88 : subboxTail N d hb 4 ![8,8,10]≤(39558287899/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=4) (P:=(134874120377/125000000000:ℝ)) (E:=(39558287899/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n87 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n91 : subboxTail N d hb 8 ![8,8,10]≤(782429071/500000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=4) (t:=8) (Y:=(39558287899/1000000000000:ℝ)) (B:=(782429071/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n88 N d hb hSeed) (by norm_num)

private theorem n92 : subboxRatio N d hb 5 ![8,8,10]≤(1034466250301/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1026129330649/1000000000000:ℝ)) (P:=(1034466250301/1000000000000:ℝ)) (Y:=(782429071/500000000000:ℝ)) (E:=(39558287899/1000000000000:ℝ)) (C:=(198892654243/1000000000000:ℝ)) (L:=(311238789/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n91 N d hb hSeed) (n88 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n94 : subboxTail N d hb 5 ![8,8,10]≤(17238246097/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1034466250301/1000000000000:ℝ)) (E:=(17238246097/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n92 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n272 : subboxTail N d hb 8 ![8,8,10]≤(753978439/500000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(17238246097/1000000000000:ℝ)) (B:=(753978439/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n94 N d hb hSeed) (by norm_num)

private theorem n273 : subboxRatio N d hb 4 ![8,10,10]≤(1101443529397/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![4,8,10]) (c₂:=![8,8,10])
    (A:=(134874120377/125000000000:ℝ)) (P:=(1101443529397/1000000000000:ℝ)) (Y:=(753978439/500000000000:ℝ)) (E:=(17238246097/1000000000000:ℝ)) (C:=(98529716909/500000000000:ℝ)) (L:=(37144641/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n87 N d hb hSeed) (n272 N d hb hSeed) (n94 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n275 : subboxTail N d hb 4 ![8,10,10]≤(50852932233/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=4) (P:=(1101443529397/1000000000000:ℝ)) (E:=(50852932233/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n273 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n278 : subboxTail N d hb 8 ![8,10,10]≤(2586020717/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=4) (t:=8) (Y:=(50852932233/1000000000000:ℝ)) (B:=(2586020717/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n275 N d hb hSeed) (by norm_num)

private theorem n279 : subboxRatio N d hb 5 ![8,10,10]≤(1046030320383/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1034466250301/1000000000000:ℝ)) (P:=(1046030320383/1000000000000:ℝ)) (Y:=(2586020717/1000000000000:ℝ)) (E:=(50852932233/1000000000000:ℝ)) (C:=(225505947237/1000000000000:ℝ)) (L:=(583163051/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n92 N d hb hSeed) (n278 N d hb hSeed) (n275 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n282 : subboxTail N d hb 5 ![8,10,10]≤(23027364199/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(1046030320383/1000000000000:ℝ)) (E:=(23027364199/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n279 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n480 : subboxTail N d hb 8 ![8,10,10]≤(1198286791/500000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(23027364199/1000000000000:ℝ)) (B:=(1198286791/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n282 N d hb hSeed) (by norm_num)

private theorem n481 : subboxRatio N d hb 5 ![8,10,12]≤(52790150953/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=12)
    (a:=![8,8,10]) (b:=![8,10,12]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1034466250301/1000000000000:ℝ)) (P:=(52790150953/50000000000:ℝ)) (Y:=(1198286791/500000000000:ℝ)) (E:=(23027364199/1000000000000:ℝ)) (C:=(9790962327/200000000000:ℝ)) (L:=(3666369/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n92 N d hb hSeed) (n480 N d hb hSeed) (n282 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n571 : subboxRatio N d hb 4 ![10,10,10]≤(56557738863/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![4,10,10]) (c₂:=![8,10,10])
    (A:=(1101443529397/1000000000000:ℝ)) (P:=(56557738863/50000000000:ℝ)) (Y:=(1198286791/500000000000:ℝ)) (E:=(23027364199/1000000000000:ℝ)) (C:=(44251468511/200000000000:ℝ)) (L:=(530259501/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n273 N d hb hSeed) (n480 N d hb hSeed) (n282 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n574 : subboxTail N d hb 4 ![10,10,10]≤(65861849123/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=4) (P:=(56557738863/50000000000:ℝ)) (E:=(65861849123/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n571 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n577 : subboxTail N d hb 8 ![10,10,10]≤(433778317/100000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=4) (t:=8) (Y:=(65861849123/1000000000000:ℝ)) (B:=(433778317/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n574 N d hb hSeed) (by norm_num)

private theorem n578 : subboxRatio N d hb 5 ![10,10,10]≤(1062421601567/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1046030320383/1000000000000:ℝ)) (P:=(1062421601567/1000000000000:ℝ)) (Y:=(433778317/100000000000:ℝ)) (E:=(65861849123/1000000000000:ℝ)) (C:=(256635634947/1000000000000:ℝ)) (L:=(556614869/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n279 N d hb hSeed) (n577 N d hb hSeed) (n574 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n582 : subboxTail N d hb 5 ![10,10,10]≤(31241263041/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1062421601567/1000000000000:ℝ)) (E:=(31241263041/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n578 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n583 : subboxTail N d hb 6 ![10,10,10]≤(3904939493/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(31241263041/1000000000000:ℝ)) (B:=(3904939493/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n582 N d hb hSeed) (by norm_num)

private theorem n584 : subboxRatio N d hb 6 ![10,10,10]≤(64467718299/62500000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(3904939493/250000000000:ℝ)) (P:=(64467718299/62500000000:ℝ)) (n583 N d hb hSeed) (by norm_num)

private theorem n1005 : subboxTail N d hb 8 ![10,10,10]≤(780900551/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(31241263041/1000000000000:ℝ)) (B:=(780900551/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n582 N d hb hSeed) (by norm_num)

private theorem n1006 : subboxRatio N d hb 5 ![10,10,12]≤(1075843420509/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=12)
    (a:=![8,10,10]) (b:=![10,10,12]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1046030320383/1000000000000:ℝ)) (P:=(1075843420509/1000000000000:ℝ)) (Y:=(780900551/200000000000:ℝ)) (E:=(31241263041/1000000000000:ℝ)) (C:=(97634407/1562500000:ℝ)) (L:=(243976839/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n279 N d hb hSeed) (n1005 N d hb hSeed) (n582 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n1009 : subboxTail N d hb 5 ![10,10,12]≤(37976401213/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=5) (P:=(1075843420509/1000000000000:ℝ)) (E:=(37976401213/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n1006 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n1013 : subboxTail N d hb 10 ![10,10,12]≤(28844141/20000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=5) (t:=10) (Y:=(37976401213/1000000000000:ℝ)) (B:=(28844141/20000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1009 N d hb hSeed) (by norm_num)

private theorem n1014 : subboxRatio N d hb 6 ![10,10,12]≤(103928954071/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(64467718299/62500000000:ℝ)) (P:=(103928954071/100000000000:ℝ)) (Y:=(28844141/20000000000:ℝ)) (E:=(37976401213/1000000000000:ℝ)) (C:=(270274780241/1000000000000:ℝ)) (L:=(389792193/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n584 N d hb hSeed) (n1013 N d hb hSeed) (n1009 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n1016 : subboxTail N d hb 6 ![10,10,12]≤(2456544683/125000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(103928954071/100000000000:ℝ)) (E:=(2456544683/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n1014 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n1456 : subboxTail N d hb 8 ![10,10,12]≤(5303381551/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=8) (Y:=(2456544683/125000000000:ℝ)) (B:=(5303381551/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1016 N d hb hSeed) (by norm_num)

private theorem n1457 : subboxRatio N d hb 5 ![10,12,12]≤(109308105091/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=8) (v:=12)
    (a:=![8,10,12]) (b:=![10,12,12]) (c₁:=![5,10,12]) (c₂:=![10,10,12])
    (A:=(52790150953/50000000000:ℝ)) (P:=(109308105091/100000000000:ℝ)) (Y:=(5303381551/1000000000000:ℝ)) (E:=(2456544683/125000000000:ℝ)) (C:=(4551519987/62500000000:ℝ)) (L:=(193107577/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n481 N d hb hSeed) (n1456 N d hb hSeed) (n1016 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n1462 : subboxTail N d hb 5 ![10,12,12]≤(46641772271/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=5) (P:=(109308105091/100000000000:ℝ)) (E:=(46641772271/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n1457 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n1466 : subboxTail N d hb 10 ![10,12,12]≤(2175454921/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=5) (t:=10) (Y:=(46641772271/1000000000000:ℝ)) (B:=(2175454921/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1462 N d hb hSeed) (by norm_num)

private theorem n1467 : subboxRatio N d hb 6 ![10,12,12]≤(41975823909/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(103928954071/100000000000:ℝ)) (P:=(41975823909/40000000000:ℝ)) (Y:=(2175454921/1000000000000:ℝ)) (E:=(46641772271/1000000000000:ℝ)) (C:=(7335842971/25000000000:ℝ)) (L:=(638351827/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1014 N d hb hSeed) (n1466 N d hb hSeed) (n1462 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n1471 : subboxTail N d hb 6 ![10,12,12]≤(4942576493/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(41975823909/40000000000:ℝ)) (E:=(4942576493/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n1467 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2052 : subboxTail N d hb 10 ![10,12,12]≤(16380571/7812500000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(4942576493/200000000000:ℝ)) (B:=(16380571/7812500000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1471 N d hb hSeed) (by norm_num)

private theorem n2053 : subboxRatio N d hb 5 ![12,12,12]≤(557415773571/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![5,12,12]) (c₂:=![10,12,12])
    (A:=(109308105091/100000000000:ℝ)) (P:=(557415773571/500000000000:ℝ)) (Y:=(16380571/7812500000:ℝ)) (E:=(4942576493/200000000000:ℝ)) (C:=(291278078667/1000000000000:ℝ)) (L:=(610726559/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1457 N d hb hSeed) (n2052 N d hb hSeed) (n1471 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2059 : subboxTail N d hb 5 ![12,12,12]≤(57606307047/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=5) (P:=(557415773571/500000000000:ℝ)) (E:=(57606307047/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n2053 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2064 : subboxTail N d hb 10 ![12,12,12]≤(829621653/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=5) (t:=10) (Y:=(57606307047/1000000000000:ℝ)) (B:=(829621653/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2059 N d hb hSeed) (by norm_num)

private theorem n2065 : subboxRatio N d hb 6 ![12,12,12]≤(1062658554603/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(41975823909/40000000000:ℝ)) (P:=(1062658554603/1000000000000:ℝ)) (Y:=(829621653/250000000000:ℝ)) (E:=(57606307047/1000000000000:ℝ)) (C:=(63858396581/200000000000:ℝ)) (L:=(105956617/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1467 N d hb hSeed) (n2064 N d hb hSeed) (n2059 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2071 : subboxTail N d hb 6 ![12,12,12]≤(31360088241/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1062658554603/1000000000000:ℝ)) (E:=(31360088241/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n2065 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2072 : subboxTail N d hb 7 ![12,12,12]≤(17610573071/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(31360088241/1000000000000:ℝ)) (B:=(17610573071/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2071 N d hb hSeed) (by norm_num)

private theorem n2073 : subboxRatio N d hb 7 ![12,12,12]≤(517765639213/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(17610573071/1000000000000:ℝ)) (P:=(517765639213/500000000000:ℝ)) (n2072 N d hb hSeed) (by norm_num)

private theorem n2573 : subboxTail N d hb 10 ![12,12,12]≤(3118617609/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(31360088241/1000000000000:ℝ)) (B:=(3118617609/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2071 N d hb hSeed) (by norm_num)

private theorem n2574 : subboxRatio N d hb 6 ![12,12,14]≤(1074171121757/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,12,12]) (b:=![12,12,14]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(41975823909/40000000000:ℝ)) (P:=(1074171121757/1000000000000:ℝ)) (Y:=(3118617609/1000000000000:ℝ)) (E:=(31360088241/1000000000000:ℝ)) (C:=(99445434753/1000000000000:ℝ)) (L:=(310132283/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1467 N d hb hSeed) (n2573 N d hb hSeed) (n2071 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2577 : subboxTail N d hb 6 ![12,12,14]≤(18568353437/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=6) (P:=(1074171121757/1000000000000:ℝ)) (E:=(18568353437/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n2574 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2583 : subboxTail N d hb 12 ![12,12,14]≤(689567499/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=6) (t:=12) (Y:=(18568353437/500000000000:ℝ)) (B:=(689567499/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2577 N d hb hSeed) (by norm_num)

private theorem n2584 : subboxRatio N d hb 7 ![12,12,14]≤(130346372433/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(517765639213/500000000000:ℝ)) (P:=(130346372433/125000000000:ℝ)) (Y:=(689567499/500000000000:ℝ)) (E:=(18568353437/500000000000:ℝ)) (C:=(33363207507/100000000000:ℝ)) (L:=(460123671/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n2073 N d hb hSeed) (n2583 N d hb hSeed) (n2577 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2586 : subboxTail N d hb 7 ![12,12,14]≤(21395279111/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=7) (P:=(130346372433/125000000000:ℝ)) (E:=(21395279111/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n2584 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3104 : subboxTail N d hb 12 ![12,12,14]≤(1373054973/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=7) (t:=12) (Y:=(21395279111/1000000000000:ℝ)) (B:=(1373054973/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2586 N d hb hSeed) (by norm_num)

private theorem n3105 : subboxRatio N d hb 6 ![12,14,14]≤(1088300544359/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![6,12,14]) (c₂:=![12,12,14])
    (A:=(1074171121757/1000000000000:ℝ)) (P:=(1088300544359/1000000000000:ℝ)) (Y:=(1373054973/1000000000000:ℝ)) (E:=(21395279111/1000000000000:ℝ)) (C:=(166693241509/500000000000:ℝ)) (L:=(28609873/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n2574 N d hb hSeed) (n3104 N d hb hSeed) (n2586 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3110 : subboxTail N d hb 6 ![12,14,14]≤(11059167273/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=6) (P:=(1088300544359/1000000000000:ℝ)) (E:=(11059167273/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3105 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3116 : subboxTail N d hb 12 ![12,14,14]≤(1956882893/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=6) (t:=12) (Y:=(11059167273/250000000000:ℝ)) (B:=(1956882893/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3110 N d hb hSeed) (by norm_num)

private theorem n3117 : subboxRatio N d hb 7 ![12,14,14]≤(2054189659/1953125000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(130346372433/125000000000:ℝ)) (P:=(2054189659/1953125000:ℝ)) (Y:=(1956882893/1000000000000:ℝ)) (E:=(11059167273/250000000000:ℝ)) (C:=(70733335009/200000000000:ℝ)) (L:=(346042133/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n2584 N d hb hSeed) (n3116 N d hb hSeed) (n3110 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3122 : subboxTail N d hb 7 ![12,14,14]≤(25889894731/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(2054189659/1953125000:ℝ)) (E:=(25889894731/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3117 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3515 : subboxTail N d hb 12 ![12,14,14]≤(1903934119/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(25889894731/1000000000000:ℝ)) (B:=(1903934119/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3122 N d hb hSeed) (by norm_num)

private theorem n3516 : subboxRatio N d hb 6 ![14,14,14]≤(552734301053/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![6,14,14]) (c₂:=![12,14,14])
    (A:=(1088300544359/1000000000000:ℝ)) (P:=(552734301053/500000000000:ℝ)) (Y:=(1903934119/1000000000000:ℝ)) (E:=(25889894731/1000000000000:ℝ)) (C:=(352053489073/1000000000000:ℝ)) (L:=(670286649/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3105 N d hb hSeed) (n3515 N d hb hSeed) (n3122 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3524 : subboxTail N d hb 6 ![14,14,14]≤(10576354313/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=6) (P:=(552734301053/500000000000:ℝ)) (E:=(10576354313/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3516 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3530 : subboxTail N d hb 12 ![14,14,14]≤(699120441/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=6) (t:=12) (Y:=(10576354313/200000000000:ℝ)) (B:=(699120441/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3524 N d hb hSeed) (by norm_num)

private theorem n3531 : subboxRatio N d hb 7 ![14,14,14]≤(33217855023/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(2054189659/1953125000:ℝ)) (P:=(33217855023/31250000000:ℝ)) (Y:=(699120441/250000000000:ℝ)) (E:=(10576354313/200000000000:ℝ)) (C:=(375349059443/1000000000000:ℝ)) (L:=(1049656799/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3117 N d hb hSeed) (n3530 N d hb hSeed) (n3524 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3539 : subboxTail N d hb 7 ![14,14,14]≤(31516955677/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(33217855023/31250000000:ℝ)) (E:=(31516955677/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3531 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3549 : subboxTail N d hb 11 ![14,14,14]≤(4370886739/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=11) (Y:=(31516955677/1000000000000:ℝ)) (B:=(4370886739/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3539 N d hb hSeed) (by norm_num)

private theorem n4271 : subboxRatio N d hb 5 ![8,8,10]≤(1034407349377/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1026129330649/1000000000000:ℝ)) (P:=(1034407349377/1000000000000:ℝ)) (Y:=(753978439/500000000000:ℝ)) (E:=(17238246097/1000000000000:ℝ)) (C:=(98529716909/500000000000:ℝ)) (L:=(37144641/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n272 N d hb hSeed) (n94 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n4273 : subboxTail N d hb 5 ![8,8,10]≤(3441753883/200000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1034407349377/1000000000000:ℝ)) (E:=(3441753883/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n4271 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n4452 : subboxRatio N d hb 5 ![8,10,10]≤(1045764117137/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1034407349377/1000000000000:ℝ)) (P:=(1045764117137/1000000000000:ℝ)) (Y:=(1198286791/500000000000:ℝ)) (E:=(23027364199/1000000000000:ℝ)) (C:=(44251468511/200000000000:ℝ)) (L:=(530259501/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n4271 N d hb hSeed) (n480 N d hb hSeed) (n282 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n4455 : subboxTail N d hb 5 ![8,10,10]≤(22894051917/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(1045764117137/1000000000000:ℝ)) (E:=(22894051917/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n4452 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n4750 : subboxRatio N d hb 5 ![10,10,10]≤(66353527849/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1045764117137/1000000000000:ℝ)) (P:=(66353527849/62500000000:ℝ)) (Y:=(780900551/200000000000:ℝ)) (E:=(31241263041/1000000000000:ℝ)) (C:=(62493009849/250000000000:ℝ)) (L:=(244004129/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n4452 N d hb hSeed) (n1005 N d hb hSeed) (n582 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n4754 : subboxTail N d hb 5 ![10,10,10]≤(192859857/6250000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(66353527849/62500000000:ℝ)) (E:=(192859857/6250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n4750 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n4755 : subboxTail N d hb 6 ![10,10,10]≤(769492147/50000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(192859857/6250000000:ℝ)) (B:=(769492147/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n4754 N d hb hSeed) (by norm_num)

private theorem n4756 : subboxRatio N d hb 6 ![10,10,10]≤(515508266573/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(769492147/50000000000:ℝ)) (P:=(515508266573/500000000000:ℝ)) (n4755 N d hb hSeed) (by norm_num)

private theorem n5167 : subboxTail N d hb 8 ![10,10,10]≤(1914030797/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(192859857/6250000000:ℝ)) (B:=(1914030797/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n4754 N d hb hSeed) (by norm_num)

private theorem n5168 : subboxRatio N d hb 5 ![10,10,12]≤(16801837449/15625000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=12)
    (a:=![8,10,10]) (b:=![10,10,12]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1045764117137/1000000000000:ℝ)) (P:=(16801837449/15625000000:ℝ)) (Y:=(1914030797/500000000000:ℝ)) (E:=(192859857/6250000000:ℝ)) (C:=(7733916371/125000000000:ℝ)) (L:=(47369453/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n4452 N d hb hSeed) (n5167 N d hb hSeed) (n4754 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n5171 : subboxTail N d hb 5 ![10,10,12]≤(37712357537/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=5) (P:=(16801837449/15625000000:ℝ)) (E:=(37712357537/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n5168 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n5176 : subboxTail N d hb 10 ![10,10,12]≤(1422221911/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=5) (t:=10) (Y:=(37712357537/1000000000000:ℝ)) (B:=(1422221911/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n5171 N d hb hSeed) (by norm_num)

private theorem n5177 : subboxRatio N d hb 6 ![10,10,12]≤(207741363963/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(515508266573/500000000000:ℝ)) (P:=(207741363963/200000000000:ℝ)) (Y:=(1422221911/1000000000000:ℝ)) (E:=(37712357537/1000000000000:ℝ)) (C:=(26952153601/100000000000:ℝ)) (L:=(383319433/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n4756 N d hb hSeed) (n5176 N d hb hSeed) (n5171 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n5179 : subboxTail N d hb 6 ![10,10,12]≤(77442657/4000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(207741363963/200000000000:ℝ)) (E:=(77442657/4000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n5177 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n5614 : subboxRatio N d hb 6 ![10,12,12]≤(131077455937/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(207741363963/200000000000:ℝ)) (P:=(131077455937/125000000000:ℝ)) (Y:=(16380571/7812500000:ℝ)) (E:=(4942576493/200000000000:ℝ)) (C:=(291278078667/1000000000000:ℝ)) (L:=(610726559/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n5177 N d hb hSeed) (n2052 N d hb hSeed) (n1471 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n5618 : subboxTail N d hb 6 ![10,12,12]≤(2432420707/100000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(131077455937/125000000000:ℝ)) (E:=(2432420707/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n5614 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n6179 : subboxRatio N d hb 6 ![12,12,12]≤(106154262771/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(131077455937/125000000000:ℝ)) (P:=(106154262771/100000000000:ℝ)) (Y:=(3118617609/1000000000000:ℝ)) (E:=(31360088241/1000000000000:ℝ)) (C:=(315349702319/1000000000000:ℝ)) (L:=(491727567/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n5614 N d hb hSeed) (n2573 N d hb hSeed) (n2071 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n6185 : subboxTail N d hb 6 ![12,12,12]≤(30800505713/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(106154262771/100000000000:ℝ)) (E:=(30800505713/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n6179 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n6186 : subboxTail N d hb 7 ![12,12,12]≤(17244508543/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(30800505713/1000000000000:ℝ)) (B:=(17244508543/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n6185 N d hb hSeed) (by norm_num)

private theorem n6187 : subboxRatio N d hb 7 ![12,12,12]≤(1034786390161/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(17244508543/1000000000000:ℝ)) (P:=(1034786390161/1000000000000:ℝ)) (n6186 N d hb hSeed) (by norm_num)

private theorem n6195 : subboxTail N d hb 8 ![12,12,12]≤(9654811439/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(30800505713/1000000000000:ℝ)) (B:=(9654811439/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n6185 N d hb hSeed) (by norm_num)

private theorem n6196 : subboxRatio N d hb 8 ![12,12,12]≤(509701419131/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(9654811439/1000000000000:ℝ)) (P:=(509701419131/500000000000:ℝ)) (n6195 N d hb hSeed) (by norm_num)

private theorem n6653 : subboxTail N d hb 10 ![12,12,12]≤(3026423813/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(30800505713/1000000000000:ℝ)) (B:=(3026423813/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n6185 N d hb hSeed) (by norm_num)

private theorem n6654 : subboxRatio N d hb 6 ![12,12,14]≤(214586985177/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,12,12]) (b:=![12,12,14]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(131077455937/125000000000:ℝ)) (P:=(214586985177/200000000000:ℝ)) (Y:=(3026423813/1000000000000:ℝ)) (E:=(30800505713/1000000000000:ℝ)) (C:=(12282362509/125000000000:ℝ)) (L:=(11894923/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n5614 N d hb hSeed) (n6653 N d hb hSeed) (n6185 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n6657 : subboxTail N d hb 6 ![12,12,14]≤(18258044781/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=6) (P:=(214586985177/200000000000:ℝ)) (E:=(18258044781/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n6654 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n6667 : subboxTail N d hb 12 ![12,12,14]≤(1333424797/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=6) (t:=12) (Y:=(18258044781/500000000000:ℝ)) (B:=(1333424797/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n6657 N d hb hSeed) (by norm_num)

private theorem n6668 : subboxRatio N d hb 7 ![12,12,14]≤(208371782111/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1034786390161/1000000000000:ℝ)) (P:=(208371782111/200000000000:ℝ)) (Y:=(1333424797/1000000000000:ℝ)) (E:=(18258044781/500000000000:ℝ)) (C:=(331763105687/1000000000000:ℝ)) (L:=(442381151/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n6187 N d hb hSeed) (n6667 N d hb hSeed) (n6657 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n6670 : subboxTail N d hb 7 ![12,12,14]≤(20938631301/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=7) (P:=(208371782111/200000000000:ℝ)) (E:=(20938631301/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n6668 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7033 : subboxTail N d hb 12 ![12,12,14]≤(1323200449/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=7) (t:=12) (Y:=(20938631301/1000000000000:ℝ)) (B:=(1323200449/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n6670 N d hb hSeed) (by norm_num)

private theorem n7034 : subboxRatio N d hb 7 ![12,12,16]≤(1048343399201/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1034786390161/1000000000000:ℝ)) (P:=(1048343399201/1000000000000:ℝ)) (Y:=(1323200449/1000000000000:ℝ)) (E:=(20938631301/1000000000000:ℝ)) (C:=(109784715287/1000000000000:ℝ)) (L:=(9079199/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n6187 N d hb hSeed) (n7033 N d hb hSeed) (n6670 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7037 : subboxTail N d hb 7 ![12,12,16]≤(24185838953/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=7) (P:=(1048343399201/1000000000000:ℝ)) (E:=(24185838953/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7034 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7044 : subboxTail N d hb 12 ![12,12,16]≤(1694189489/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=7) (t:=12) (Y:=(24185838953/1000000000000:ℝ)) (B:=(1694189489/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7037 N d hb hSeed) (by norm_num)

private theorem n7045 : subboxRatio N d hb 8 ![12,12,16]≤(514032158991/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(509701419131/500000000000:ℝ)) (P:=(514032158991/500000000000:ℝ)) (Y:=(1694189489/1000000000000:ℝ)) (E:=(24185838953/1000000000000:ℝ)) (C:=(59606094277/500000000000:ℝ)) (L:=(50492009/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n6196 N d hb hSeed) (n7044 N d hb hSeed) (n7037 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7048 : subboxTail N d hb 8 ![12,12,16]≤(14034923033/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(514032158991/500000000000:ℝ)) (E:=(14034923033/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7045 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7149 : subboxRatio N d hb 6 ![12,14,14]≤(1086797357693/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![6,12,14]) (c₂:=![12,12,14])
    (A:=(214586985177/200000000000:ℝ)) (P:=(1086797357693/1000000000000:ℝ)) (Y:=(1323200449/1000000000000:ℝ)) (E:=(20938631301/1000000000000:ℝ)) (C:=(66267553233/200000000000:ℝ)) (L:=(10960657/25000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n6654 N d hb hSeed) (n7033 N d hb hSeed) (n6670 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7154 : subboxTail N d hb 6 ![12,14,14]≤(8696145449/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=6) (P:=(1086797357693/1000000000000:ℝ)) (E:=(8696145449/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7149 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7161 : subboxTail N d hb 12 ![12,14,14]≤(945286821/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=6) (t:=12) (Y:=(8696145449/200000000000:ℝ)) (B:=(945286821/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7154 N d hb hSeed) (by norm_num)

private theorem n7162 : subboxRatio N d hb 7 ![12,14,14]≤(210123893447/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(208371782111/200000000000:ℝ)) (P:=(210123893447/200000000000:ℝ)) (Y:=(945286821/500000000000:ℝ)) (E:=(8696145449/200000000000:ℝ)) (C:=(351640535809/1000000000000:ℝ)) (L:=(83100291/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n6668 N d hb hSeed) (n7161 N d hb hSeed) (n7154 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7167 : subboxTail N d hb 7 ![12,14,14]≤(12662983699/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(210123893447/200000000000:ℝ)) (E:=(12662983699/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7162 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7548 : subboxTail N d hb 12 ![14,14,14]≤(533464927/200000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(31516955677/1000000000000:ℝ)) (B:=(533464927/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3539 N d hb hSeed) (by norm_num)

private theorem n7549 : subboxRatio N d hb 7 ![14,14,14]≤(132693054473/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=11) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(210123893447/200000000000:ℝ)) (P:=(132693054473/125000000000:ℝ)) (Y:=(533464927/200000000000:ℝ)) (E:=(4370886739/1000000000000:ℝ)) (C:=(46550318763/125000000000:ℝ)) (L:=(31041203/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n7162 N d hb hSeed) (n7548 N d hb hSeed) (n3549 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7557 : subboxTail N d hb 7 ![14,14,14]≤(30801412327/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(132693054473/125000000000:ℝ)) (E:=(30801412327/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7549 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7558 : subboxTail N d hb 8 ![14,14,14]≤(1873493321/100000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(30801412327/1000000000000:ℝ)) (B:=(1873493321/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7557 N d hb hSeed) (by norm_num)

private theorem n7559 : subboxRatio N d hb 8 ![14,14,14]≤(1037820864143/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(1873493321/100000000000:ℝ)) (P:=(1037820864143/1000000000000:ℝ)) (n7558 N d hb hSeed) (by norm_num)

private theorem n7824 : subboxTail N d hb 12 ![14,14,14]≤(2564355453/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(30801412327/1000000000000:ℝ)) (B:=(2564355453/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7557 N d hb hSeed) (by norm_num)

private theorem n7825 : subboxRatio N d hb 7 ![14,14,16]≤(535666556689/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(210123893447/200000000000:ℝ)) (P:=(535666556689/500000000000:ℝ)) (Y:=(2564355453/1000000000000:ℝ)) (E:=(30801412327/1000000000000:ℝ)) (C:=(68437806107/500000000000:ℝ)) (L:=(175498861/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n7162 N d hb hSeed) (n7824 N d hb hSeed) (n7557 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7828 : subboxTail N d hb 7 ![14,14,16]≤(8928011009/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(535666556689/500000000000:ℝ)) (E:=(8928011009/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7825 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7840 : subboxTail N d hb 14 ![14,14,16]≤(127535009/100000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=14) (Y:=(8928011009/250000000000:ℝ)) (B:=(127535009/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7828 N d hb hSeed) (by norm_num)

private theorem n7841 : subboxRatio N d hb 8 ![14,14,16]≤(1044346189217/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1037820864143/1000000000000:ℝ)) (P:=(1044346189217/1000000000000:ℝ)) (Y:=(127535009/100000000000:ℝ)) (E:=(8928011009/250000000000:ℝ)) (C:=(96484710229/250000000000:ℝ)) (L:=(98441427/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n7559 N d hb hSeed) (n7840 N d hb hSeed) (n7828 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7843 : subboxTail N d hb 8 ![14,14,16]≤(22184006657/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1044346189217/1000000000000:ℝ)) (E:=(22184006657/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7841 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7853 : subboxTail N d hb 12 ![14,14,16]≤(660830343/200000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(22184006657/1000000000000:ℝ)) (B:=(660830343/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7843 N d hb hSeed) (by norm_num)

private theorem n7962 : subboxTail N d hb 14 ![14,14,16]≤(1275175551/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(22184006657/1000000000000:ℝ)) (B:=(1275175551/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7843 N d hb hSeed) (by norm_num)

private theorem n7963 : subboxRatio N d hb 7 ![14,16,16]≤(43318986649/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=12) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![7,14,16]) (c₂:=![14,14,16])
    (A:=(535666556689/500000000000:ℝ)) (P:=(43318986649/40000000000:ℝ)) (Y:=(1275175551/1000000000000:ℝ)) (E:=(660830343/200000000000:ℝ)) (C:=(385931295229/1000000000000:ℝ)) (L:=(61516269/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n7825 N d hb hSeed) (n7962 N d hb hSeed) (n7853 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7968 : subboxTail N d hb 7 ![14,16,16]≤(41558987939/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=7) (P:=(43318986649/40000000000:ℝ)) (E:=(41558987939/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7963 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7978 : subboxTail N d hb 14 ![14,16,16]≤(1727149479/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=7) (t:=14) (Y:=(41558987939/1000000000000:ℝ)) (B:=(1727149479/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7968 N d hb hSeed) (by norm_num)

private theorem n7979 : subboxRatio N d hb 8 ![14,16,16]≤(1052181987477/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1044346189217/1000000000000:ℝ)) (P:=(1052181987477/1000000000000:ℝ)) (Y:=(1727149479/1000000000000:ℝ)) (E:=(41558987939/1000000000000:ℝ)) (C:=(201512899007/500000000000:ℝ)) (L:=(696085797/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n7841 N d hb hSeed) (n7978 N d hb hSeed) (n7968 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7985 : subboxTail N d hb 8 ![14,16,16]≤(3263597393/125000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1052181987477/1000000000000:ℝ)) (E:=(3263597393/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7979 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n8101 : subboxTail N d hb 14 ![14,16,16]≤(423951813/250000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(3263597393/125000000000:ℝ)) (B:=(423951813/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7985 N d hb hSeed) (by norm_num)

private theorem n8102 : subboxRatio N d hb 7 ![16,16,16]≤(1096752928621/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![7,16,16]) (c₂:=![14,16,16])
    (A:=(43318986649/40000000000:ℝ)) (P:=(1096752928621/1000000000000:ℝ)) (Y:=(423951813/250000000000:ℝ)) (E:=(3263597393/125000000000:ℝ)) (C:=(401972776139/1000000000000:ℝ)) (L:=(170417087/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n7963 N d hb hSeed) (n8101 N d hb hSeed) (n7985 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n8110 : subboxTail N d hb 7 ![16,16,16]≤(48490211923/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=7) (P:=(1096752928621/1000000000000:ℝ)) (E:=(48490211923/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n8102 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n8116 : subboxTail N d hb 14 ![16,16,16]≤(2351300653/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=7) (t:=14) (Y:=(48490211923/1000000000000:ℝ)) (B:=(2351300653/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n8110 N d hb hSeed) (by norm_num)

private theorem n8117 : subboxRatio N d hb 8 ![16,16,16]≤(1061652737711/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1052181987477/1000000000000:ℝ)) (P:=(1061652737711/1000000000000:ℝ)) (Y:=(2351300653/1000000000000:ℝ)) (E:=(48490211923/1000000000000:ℝ)) (C:=(421184708117/1000000000000:ℝ)) (L:=(990331879/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n7979 N d hb hSeed) (n8116 N d hb hSeed) (n8110 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n8127 : subboxTail N d hb 8 ![16,16,16]≤(30855717881/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1061652737711/1000000000000:ℝ)) (E:=(30855717881/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n8117 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n8260 : subboxTail N d hb 8 ![8,8,10]≤(751916663/500000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(3441753883/200000000000:ℝ)) (B:=(751916663/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n4273 N d hb hSeed) (by norm_num)

private theorem n8261 : subboxRatio N d hb 5 ![8,8,10]≤(1034403075621/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1026129330649/1000000000000:ℝ)) (P:=(1034403075621/1000000000000:ℝ)) (Y:=(751916663/500000000000:ℝ)) (E:=(3441753883/200000000000:ℝ)) (C:=(19692457929/100000000000:ℝ)) (L:=(59228349/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n8260 N d hb hSeed) (n4273 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n8263 : subboxTail N d hb 5 ![8,8,10]≤(8603315319/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1034403075621/1000000000000:ℝ)) (E:=(8603315319/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n8261 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n8429 : subboxTail N d hb 8 ![8,10,10]≤(2374413/1000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(22894051917/1000000000000:ℝ)) (B:=(2374413/1000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n4455 N d hb hSeed) (by norm_num)

private theorem n8430 : subboxRatio N d hb 5 ![8,10,10]≤(1045736215841/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1034403075621/1000000000000:ℝ)) (P:=(1045736215841/1000000000000:ℝ)) (Y:=(2374413/1000000000:ℝ)) (E:=(22894051917/1000000000000:ℝ)) (C:=(220744080019/1000000000000:ℝ)) (L:=(524137613/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n8261 N d hb hSeed) (n8429 N d hb hSeed) (n4455 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n8433 : subboxTail N d hb 5 ![8,10,10]≤(2288007933/100000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(1045736215841/1000000000000:ℝ)) (E:=(2288007933/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n8430 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n8709 : subboxRatio N d hb 5 ![10,10,10]≤(1061545263321/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1045736215841/1000000000000:ℝ)) (P:=(1061545263321/1000000000000:ℝ)) (Y:=(1914030797/500000000000:ℝ)) (E:=(192859857/6250000000:ℝ)) (C:=(124369742067/500000000000:ℝ)) (L:=(476095033/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n8430 N d hb hSeed) (n5167 N d hb hSeed) (n4754 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n8713 : subboxTail N d hb 5 ![10,10,10]≤(15400913637/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1061545263321/1000000000000:ℝ)) (E:=(15400913637/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n8709 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n8714 : subboxTail N d hb 6 ![10,10,10]≤(7678241749/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(15400913637/500000000000:ℝ)) (B:=(7678241749/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n8713 N d hb hSeed) (by norm_num)

private theorem n8715 : subboxRatio N d hb 6 ![10,10,10]≤(515474394291/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(7678241749/500000000000:ℝ)) (P:=(515474394291/500000000000:ℝ)) (n8714 N d hb hSeed) (by norm_num)

private theorem n9118 : subboxTail N d hb 10 ![10,10,12]≤(279188217/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(77442657/4000000000:ℝ)) (B:=(279188217/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n5179 N d hb hSeed) (by norm_num)

private theorem n9119 : subboxRatio N d hb 6 ![10,10,12]≤(207720204049/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(515474394291/500000000000:ℝ)) (P:=(207720204049/200000000000:ℝ)) (Y:=(279188217/200000000000:ℝ)) (E:=(77442657/4000000000:ℝ)) (C:=(268518008779/1000000000000:ℝ)) (L:=(9370883/25000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n8715 N d hb hSeed) (n9118 N d hb hSeed) (n5179 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n9121 : subboxTail N d hb 6 ![10,10,12]≤(19307705111/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(207720204049/200000000000:ℝ)) (E:=(19307705111/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n9119 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n9532 : subboxTail N d hb 10 ![10,12,12]≤(127627571/62500000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(2432420707/100000000000:ℝ)) (B:=(127627571/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n5618 N d hb hSeed) (by norm_num)

private theorem n9533 : subboxRatio N d hb 6 ![10,12,12]≤(262110701227/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(207720204049/200000000000:ℝ)) (P:=(262110701227/250000000000:ℝ)) (Y:=(127627571/62500000000:ℝ)) (E:=(2432420707/100000000000:ℝ)) (C:=(28974296319/100000000000:ℝ)) (L:=(591667049/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n9119 N d hb hSeed) (n9532 N d hb hSeed) (n5618 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n9537 : subboxTail N d hb 6 ![10,12,12]≤(6058907319/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(262110701227/250000000000:ℝ)) (E:=(6058907319/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n9533 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n10071 : subboxRatio N d hb 6 ![12,12,12]≤(1061247631841/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(262110701227/250000000000:ℝ)) (P:=(1061247631841/1000000000000:ℝ)) (Y:=(3026423813/1000000000000:ℝ)) (E:=(30800505713/1000000000000:ℝ)) (C:=(313462757073/1000000000000:ℝ)) (L:=(59291947/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n9533 N d hb hSeed) (n6653 N d hb hSeed) (n6185 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n10077 : subboxTail N d hb 6 ![12,12,12]≤(7663147371/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1061247631841/1000000000000:ℝ)) (E:=(7663147371/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n10071 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n10078 : subboxTail N d hb 7 ![12,12,12]≤(17147929807/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(7663147371/250000000000:ℝ)) (B:=(17147929807/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n10077 N d hb hSeed) (by norm_num)

private theorem n10079 : subboxRatio N d hb 7 ![12,12,12]≤(1034589911111/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(17147929807/1000000000000:ℝ)) (P:=(1034589911111/1000000000000:ℝ)) (n10078 N d hb hSeed) (by norm_num)

private theorem n10087 : subboxTail N d hb 8 ![12,12,12]≤(1199129917/125000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(7663147371/250000000000:ℝ)) (B:=(1199129917/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n10077 N d hb hSeed) (by norm_num)

private theorem n10088 : subboxRatio N d hb 8 ![12,12,12]≤(254819526269/250000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(1199129917/125000000000:ℝ)) (P:=(254819526269/250000000000:ℝ)) (n10087 N d hb hSeed) (by norm_num)

private theorem n10527 : subboxTail N d hb 10 ![12,12,12]≤(1501119567/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(7663147371/250000000000:ℝ)) (B:=(1501119567/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n10077 N d hb hSeed) (by norm_num)

private theorem n10528 : subboxRatio N d hb 6 ![12,12,14]≤(1072648966103/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,12,12]) (b:=![12,12,14]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(262110701227/250000000000:ℝ)) (P:=(1072648966103/1000000000000:ℝ)) (Y:=(1501119567/500000000000:ℝ)) (E:=(7663147371/250000000000:ℝ)) (C:=(48972031149/500000000000:ℝ)) (L:=(36756437/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n9533 N d hb hSeed) (n10527 N d hb hSeed) (n10077 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n10531 : subboxTail N d hb 6 ![12,12,14]≤(9093134737/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=6) (P:=(1072648966103/1000000000000:ℝ)) (E:=(9093134737/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n10528 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n10539 : subboxTail N d hb 12 ![12,12,14]≤(132296159/100000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=6) (t:=12) (Y:=(9093134737/250000000000:ℝ)) (B:=(132296159/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n10531 N d hb hSeed) (by norm_num)

private theorem n10540 : subboxRatio N d hb 7 ![12,12,14]≤(1041619637439/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1034589911111/1000000000000:ℝ)) (P:=(1041619637439/1000000000000:ℝ)) (Y:=(132296159/100000000000:ℝ)) (E:=(9093134737/250000000000:ℝ)) (C:=(13253111871/40000000000:ℝ)) (L:=(109583487/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n10079 N d hb hSeed) (n10539 N d hb hSeed) (n10531 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n10548 : subboxTail N d hb 12 ![12,12,16]≤(1662704427/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(14034923033/1000000000000:ℝ)) (B:=(1662704427/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7048 N d hb hSeed) (by norm_num)

private theorem n10549 : subboxRatio N d hb 8 ![12,12,14]≤(1023924874143/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(254819526269/250000000000:ℝ)) (P:=(1023924874143/1000000000000:ℝ)) (Y:=(1662704427/1000000000000:ℝ)) (E:=(14034923033/1000000000000:ℝ)) (C:=(43024172081/125000000000:ℝ)) (L:=(572291851/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n10088 N d hb hSeed) (n10548 N d hb hSeed) (n7048 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n10551 : subboxTail N d hb 8 ![12,12,14]≤(5982074693/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1023924874143/1000000000000:ℝ)) (E:=(5982074693/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n10549 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n10901 : subboxRatio N d hb 8 ![12,12,16]≤(1027858646353/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(254819526269/250000000000:ℝ)) (P:=(1027858646353/1000000000000:ℝ)) (Y:=(1662704427/1000000000000:ℝ)) (E:=(14034923033/1000000000000:ℝ)) (C:=(7404317533/62500000000:ℝ)) (L:=(24622383/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n10088 N d hb hSeed) (n10548 N d hb hSeed) (n7048 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n10904 : subboxTail N d hb 8 ![12,12,16]≤(6966013439/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1027858646353/1000000000000:ℝ)) (E:=(6966013439/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n10901 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n11009 : subboxTail N d hb 12 ![12,14,14]≤(366679027/200000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(12662983699/500000000000:ℝ)) (B:=(366679027/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7167 N d hb hSeed) (by norm_num)

private theorem n11010 : subboxRatio N d hb 7 ![12,14,14]≤(525146298911/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1041619637439/1000000000000:ℝ)) (P:=(525146298911/500000000000:ℝ)) (Y:=(366679027/200000000000:ℝ)) (E:=(12662983699/500000000000:ℝ)) (C:=(349845274783/1000000000000:ℝ)) (L:=(40087789/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n10540 N d hb hSeed) (n11009 N d hb hSeed) (n7167 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n11015 : subboxTail N d hb 7 ![12,14,14]≤(6290554993/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(525146298911/500000000000:ℝ)) (E:=(6290554993/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n11010 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n11381 : subboxRatio N d hb 7 ![14,14,14]≤(1061079263209/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(525146298911/500000000000:ℝ)) (P:=(1061079263209/1000000000000:ℝ)) (Y:=(2564355453/1000000000000:ℝ)) (E:=(30801412327/1000000000000:ℝ)) (C:=(23122940129/62500000000:ℝ)) (L:=(948727001/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n11010 N d hb hSeed) (n7824 N d hb hSeed) (n7557 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n11389 : subboxTail N d hb 7 ![14,14,14]≤(30568168231/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1061079263209/1000000000000:ℝ)) (E:=(30568168231/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n11381 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n11390 : subboxTail N d hb 8 ![14,14,14]≤(4643220839/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(30568168231/1000000000000:ℝ)) (B:=(4643220839/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n11389 N d hb hSeed) (by norm_num)

private theorem n11391 : subboxRatio N d hb 8 ![14,14,14]≤(1037490718709/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(4643220839/250000000000:ℝ)) (P:=(1037490718709/1000000000000:ℝ)) (n11390 N d hb hSeed) (by norm_num)

private theorem n11639 : subboxTail N d hb 12 ![14,14,14]≤(2531156493/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(30568168231/1000000000000:ℝ)) (B:=(2531156493/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n11389 N d hb hSeed) (by norm_num)

private theorem n11640 : subboxRatio N d hb 7 ![14,14,16]≤(1070847908051/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(525146298911/500000000000:ℝ)) (P:=(1070847908051/1000000000000:ℝ)) (Y:=(2531156493/1000000000000:ℝ)) (E:=(30568168231/1000000000000:ℝ)) (C:=(68141183153/500000000000:ℝ)) (L:=(86237999/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n11010 N d hb hSeed) (n11639 N d hb hSeed) (n11389 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n11643 : subboxTail N d hb 7 ![14,14,16]≤(35468517919/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(1070847908051/1000000000000:ℝ)) (E:=(35468517919/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n11640 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n11654 : subboxTail N d hb 14 ![14,14,16]≤(314503941/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=14) (Y:=(35468517919/1000000000000:ℝ)) (B:=(314503941/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n11643 N d hb hSeed) (by norm_num)

private theorem n11655 : subboxRatio N d hb 8 ![14,14,16]≤(1304942289/1250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1037490718709/1000000000000:ℝ)) (P:=(1304942289/1250000000:ℝ)) (Y:=(314503941/250000000000:ℝ)) (E:=(35468517919/1000000000000:ℝ)) (C:=(385185065763/1000000000000:ℝ)) (L:=(121142221/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n11391 N d hb hSeed) (n11654 N d hb hSeed) (n11643 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n11787 : subboxRatio N d hb 8 ![14,16,16]≤(525853885391/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1304942289/1250000000:ℝ)) (P:=(525853885391/500000000000:ℝ)) (Y:=(423951813/250000000000:ℝ)) (E:=(3263597393/125000000000:ℝ)) (C:=(401972776139/1000000000000:ℝ)) (L:=(170417087/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n11655 N d hb hSeed) (n8101 N d hb hSeed) (n7985 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n11792 : subboxTail N d hb 8 ![14,16,16]≤(12935594937/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(525853885391/500000000000:ℝ)) (E:=(12935594937/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n11787 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n11918 : subboxTail N d hb 14 ![16,16,16]≤(2271628959/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(30855717881/1000000000000:ℝ)) (B:=(2271628959/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n8127 N d hb hSeed) (by norm_num)

private theorem n11919 : subboxRatio N d hb 8 ![16,16,16]≤(265262519259/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(525853885391/500000000000:ℝ)) (P:=(265262519259/250000000000:ℝ)) (Y:=(2271628959/1000000000000:ℝ)) (E:=(30855717881/1000000000000:ℝ)) (C:=(104778921159/250000000000:ℝ)) (L:=(476037663/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n11787 N d hb hSeed) (n11918 N d hb hSeed) (n8127 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n11927 : subboxTail N d hb 8 ![16,16,16]≤(6110706841/200000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(265262519259/250000000000:ℝ)) (E:=(6110706841/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n11919 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n12060 : subboxTail N d hb 8 ![8,8,10]≤(1503534293/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(8603315319/500000000000:ℝ)) (B:=(1503534293/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n8263 N d hb hSeed) (by norm_num)

private theorem n12061 : subboxRatio N d hb 5 ![8,8,10]≤(1034402765667/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1026129330649/1000000000000:ℝ)) (P:=(1034402765667/1000000000000:ℝ)) (Y:=(1503534293/1000000000000:ℝ)) (E:=(8603315319/500000000000:ℝ)) (C:=(196914789089/1000000000000:ℝ)) (L:=(148034069/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n12060 N d hb hSeed) (n8263 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n12063 : subboxTail N d hb 5 ![8,8,10]≤(4301618881/250000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1034402765667/1000000000000:ℝ)) (E:=(4301618881/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n12061 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n12217 : subboxTail N d hb 8 ![8,10,10]≤(5930237/2500000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(2288007933/100000000000:ℝ)) (B:=(5930237/2500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n8433 N d hb hSeed) (by norm_num)

private theorem n12218 : subboxRatio N d hb 5 ![8,10,10]≤(209146693907/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1034402765667/1000000000000:ℝ)) (P:=(209146693907/200000000000:ℝ)) (Y:=(5930237/2500000000:ℝ)) (E:=(2288007933/100000000000:ℝ)) (C:=(55172545189/250000000000:ℝ)) (L:=(52349803/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n12061 N d hb hSeed) (n12217 N d hb hSeed) (n8433 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n12221 : subboxTail N d hb 5 ![8,10,10]≤(1143935201/50000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(209146693907/200000000000:ℝ)) (E:=(1143935201/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n12218 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n12482 : subboxTail N d hb 8 ![10,10,10]≤(763400369/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(15400913637/500000000000:ℝ)) (B:=(763400369/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n8713 N d hb hSeed) (by norm_num)

private theorem n12483 : subboxRatio N d hb 5 ![10,10,10]≤(1061530804589/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(209146693907/200000000000:ℝ)) (P:=(1061530804589/1000000000000:ℝ)) (Y:=(763400369/200000000000:ℝ)) (E:=(15400913637/500000000000:ℝ)) (C:=(248559629261/1000000000000:ℝ)) (L:=(948752563/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n12218 N d hb hSeed) (n12482 N d hb hSeed) (n8713 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n12487 : subboxTail N d hb 5 ![10,10,10]≤(3079457731/100000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1061530804589/1000000000000:ℝ)) (E:=(3079457731/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n12483 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n12488 : subboxTail N d hb 6 ![10,10,10]≤(15352146171/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(3079457731/100000000000:ℝ)) (B:=(15352146171/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n12487 N d hb hSeed) (by norm_num)

private theorem n12489 : subboxRatio N d hb 6 ![10,10,10]≤(206187996147/200000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(15352146171/1000000000000:ℝ)) (P:=(206187996147/200000000000:ℝ)) (n12488 N d hb hSeed) (by norm_num)

private theorem n12879 : subboxTail N d hb 10 ![10,10,12]≤(1389582797/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(19307705111/1000000000000:ℝ)) (B:=(1389582797/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n9121 N d hb hSeed) (by norm_num)

private theorem n12880 : subboxRatio N d hb 6 ![10,10,12]≤(1038584585111/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(206187996147/200000000000:ℝ)) (P:=(1038584585111/1000000000000:ℝ)) (Y:=(1389582797/1000000000000:ℝ)) (E:=(19307705111/1000000000000:ℝ)) (C:=(268272950601/1000000000000:ℝ)) (L:=(372787477/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n12489 N d hb hSeed) (n12879 N d hb hSeed) (n9121 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n12882 : subboxTail N d hb 6 ![10,10,12]≤(9649739177/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(1038584585111/1000000000000:ℝ)) (E:=(9649739177/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n12880 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n12891 : subboxTail N d hb 9 ![10,10,12]≤(2681132987/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=9) (Y:=(9649739177/500000000000:ℝ)) (B:=(2681132987/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n12882 N d hb hSeed) (by norm_num)

private theorem n13288 : subboxTail N d hb 10 ![10,12,12]≤(2029662531/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(6058907319/250000000000:ℝ)) (B:=(2029662531/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n9537 N d hb hSeed) (by norm_num)

private theorem n13289 : subboxRatio N d hb 6 ![10,12,12]≤(262102965231/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1038584585111/1000000000000:ℝ)) (P:=(262102965231/250000000000:ℝ)) (Y:=(2029662531/1000000000000:ℝ)) (E:=(6058907319/250000000000:ℝ)) (C:=(144695415497/500000000000:ℝ)) (L:=(293682863/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n12880 N d hb hSeed) (n13288 N d hb hSeed) (n9537 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n13293 : subboxTail N d hb 6 ![10,12,12]≤(24220130017/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(262102965231/250000000000:ℝ)) (E:=(24220130017/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n13289 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n13821 : subboxRatio N d hb 6 ![12,12,12]≤(1061188977603/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(262102965231/250000000000:ℝ)) (P:=(1061188977603/1000000000000:ℝ)) (Y:=(1501119567/500000000000:ℝ)) (E:=(7663147371/250000000000:ℝ)) (C:=(3912002011/12500000000:ℝ)) (L:=(469790621/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n13289 N d hb hSeed) (n10527 N d hb hSeed) (n10077 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n13827 : subboxTail N d hb 6 ![12,12,12]≤(1224927187/40000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1061188977603/1000000000000:ℝ)) (E:=(1224927187/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n13821 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n13828 : subboxTail N d hb 7 ![12,12,12]≤(3425747309/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(1224927187/40000000000:ℝ)) (B:=(3425747309/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n13827 N d hb hSeed) (by norm_num)

private theorem n13829 : subboxRatio N d hb 7 ![12,12,12]≤(517275433353/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(3425747309/200000000000:ℝ)) (P:=(517275433353/500000000000:ℝ)) (n13828 N d hb hSeed) (by norm_num)

private theorem n13834 : subboxTail N d hb 8 ![12,12,12]≤(9580769167/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(1224927187/40000000000:ℝ)) (B:=(9580769167/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n13827 N d hb hSeed) (by norm_num)

private theorem n13835 : subboxRatio N d hb 8 ![12,12,12]≤(15925833273/15625000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(9580769167/1000000000000:ℝ)) (P:=(15925833273/15625000000:ℝ)) (n13834 N d hb hSeed) (by norm_num)

private theorem n14272 : subboxTail N d hb 12 ![12,12,14]≤(327161921/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(5982074693/500000000000:ℝ)) (B:=(327161921/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n10551 N d hb hSeed) (by norm_num)

private theorem n14273 : subboxRatio N d hb 7 ![12,12,14]≤(16274408761/15625000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(517275433353/500000000000:ℝ)) (P:=(16274408761/15625000000:ℝ)) (Y:=(327161921/250000000000:ℝ)) (E:=(5982074693/500000000000:ℝ)) (C:=(330727613403/1000000000000:ℝ)) (L:=(17312237/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n13829 N d hb hSeed) (n14272 N d hb hSeed) (n10551 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n14280 : subboxTail N d hb 12 ![12,12,16]≤(1644452963/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(6966013439/500000000000:ℝ)) (B:=(1644452963/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n10904 N d hb hSeed) (by norm_num)

private theorem n14281 : subboxRatio N d hb 8 ![12,12,14]≤(255970391119/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(15925833273/15625000000:ℝ)) (P:=(255970391119/250000000000:ℝ)) (Y:=(1644452963/1000000000000:ℝ)) (E:=(6966013439/500000000000:ℝ)) (C:=(343560776801/1000000000000:ℝ)) (L:=(564969537/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n13835 N d hb hSeed) (n14280 N d hb hSeed) (n10904 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n14283 : subboxTail N d hb 8 ![12,12,14]≤(2985621317/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(255970391119/250000000000:ℝ)) (E:=(2985621317/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n14281 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n14625 : subboxRatio N d hb 8 ![12,12,16]≤(20556066411/20000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(15925833273/15625000000:ℝ)) (P:=(20556066411/20000000000:ℝ)) (Y:=(1644452963/1000000000000:ℝ)) (E:=(6966013439/500000000000:ℝ)) (C:=(29508501839/250000000000:ℝ)) (L:=(194101373/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n13835 N d hb hSeed) (n14280 N d hb hSeed) (n10904 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n14628 : subboxTail N d hb 8 ![12,12,16]≤(1738043487/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(20556066411/20000000000:ℝ)) (E:=(1738043487/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n14625 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n14731 : subboxTail N d hb 12 ![12,14,14]≤(362624193/200000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(6290554993/250000000000:ℝ)) (B:=(362624193/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n11015 N d hb hSeed) (by norm_num)

private theorem n14732 : subboxRatio N d hb 7 ![12,14,14]≤(1050208864763/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(16274408761/15625000000:ℝ)) (P:=(1050208864763/1000000000000:ℝ)) (Y:=(362624193/200000000000:ℝ)) (E:=(6290554993/250000000000:ℝ)) (C:=(349197503351/1000000000000:ℝ)) (L:=(316568657/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n14273 N d hb hSeed) (n14731 N d hb hSeed) (n11015 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n14737 : subboxTail N d hb 7 ![12,14,14]≤(12560136993/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1050208864763/1000000000000:ℝ)) (E:=(12560136993/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n14732 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n15093 : subboxRatio N d hb 7 ![14,14,14]≤(530477377713/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1050208864763/1000000000000:ℝ)) (P:=(530477377713/500000000000:ℝ)) (Y:=(2531156493/1000000000000:ℝ)) (E:=(30568168231/1000000000000:ℝ)) (C:=(9229110409/25000000000:ℝ)) (L:=(934412909/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n14732 N d hb hSeed) (n11639 N d hb hSeed) (n11389 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n15101 : subboxTail N d hb 7 ![14,14,14]≤(15252869983/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(530477377713/500000000000:ℝ)) (E:=(15252869983/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n15093 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n15102 : subboxTail N d hb 8 ![14,14,14]≤(463238507/25000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(15252869983/500000000000:ℝ)) (B:=(463238507/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n15101 N d hb hSeed) (by norm_num)

private theorem n15103 : subboxRatio N d hb 8 ![14,14,14]≤(1037402424423/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(463238507/25000000000:ℝ)) (P:=(1037402424423/1000000000000:ℝ)) (n15102 N d hb hSeed) (by norm_num)

private theorem n15346 : subboxTail N d hb 12 ![14,14,14]≤(1261150659/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(15252869983/500000000000:ℝ)) (B:=(1261150659/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n15101 N d hb hSeed) (by norm_num)

private theorem n15347 : subboxRatio N d hb 7 ![14,14,16]≤(535361595827/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1050208864763/1000000000000:ℝ)) (P:=(535361595827/500000000000:ℝ)) (Y:=(1261150659/500000000000:ℝ)) (E:=(15252869983/500000000000:ℝ)) (C:=(136123254003/1000000000000:ℝ)) (L:=(171671931/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n14732 N d hb hSeed) (n15346 N d hb hSeed) (n15101 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n15350 : subboxTail N d hb 7 ![14,14,16]≤(17702962199/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(535361595827/500000000000:ℝ)) (E:=(17702962199/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n15347 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n15359 : subboxTail N d hb 14 ![14,14,16]≤(1253579483/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=14) (Y:=(17702962199/500000000000:ℝ)) (B:=(1253579483/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n15350 N d hb hSeed) (by norm_num)

private theorem n15360 : subboxRatio N d hb 8 ![14,14,16]≤(1043849046767/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1037402424423/1000000000000:ℝ)) (P:=(1043849046767/1000000000000:ℝ)) (Y:=(1253579483/1000000000000:ℝ)) (E:=(17702962199/500000000000:ℝ)) (C:=(384990725999/1000000000000:ℝ)) (L:=(19304659/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n15103 N d hb hSeed) (n15359 N d hb hSeed) (n15350 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n15362 : subboxTail N d hb 8 ![14,14,16]≤(21935072311/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1043849046767/1000000000000:ℝ)) (E:=(21935072311/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n15360 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n15484 : subboxTail N d hb 14 ![14,16,16]≤(834446909/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(12935594937/500000000000:ℝ)) (B:=(834446909/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n11792 N d hb hSeed) (by norm_num)

private theorem n15485 : subboxRatio N d hb 8 ![14,16,16]≤(1051567816317/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1043849046767/1000000000000:ℝ)) (P:=(1051567816317/1000000000000:ℝ)) (Y:=(834446909/500000000000:ℝ)) (E:=(12935594937/500000000000:ℝ)) (C:=(401055153063/1000000000000:ℝ)) (L:=(133863693/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n15360 N d hb hSeed) (n15484 N d hb hSeed) (n11792 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n15490 : subboxTail N d hb 8 ![14,16,16]≤(12900536193/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1051567816317/1000000000000:ℝ)) (E:=(12900536193/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n15485 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n15612 : subboxTail N d hb 14 ![16,16,16]≤(2232839691/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(6110706841/200000000000:ℝ)) (B:=(2232839691/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n11927 N d hb hSeed) (by norm_num)

private theorem n15613 : subboxRatio N d hb 8 ![16,16,16]≤(1060861454239/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1051567816317/1000000000000:ℝ)) (P:=(1060861454239/1000000000000:ℝ)) (Y:=(2232839691/1000000000000:ℝ)) (E:=(6110706841/200000000000:ℝ)) (C:=(41808574811/100000000000:ℝ)) (L:=(233379613/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n15485 N d hb hSeed) (n15612 N d hb hSeed) (n11927 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n15621 : subboxTail N d hb 8 ![16,16,16]≤(7614739793/250000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1060861454239/1000000000000:ℝ)) (E:=(7614739793/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n15613 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n15754 : subboxTail N d hb 8 ![8,8,10]≤(751756303/500000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(4301618881/250000000000:ℝ)) (B:=(751756303/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n12063 N d hb hSeed) (by norm_num)

private theorem n15755 : subboxRatio N d hb 5 ![8,8,10]≤(258600685797/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1026129330649/1000000000000:ℝ)) (P:=(258600685797/250000000000:ℝ)) (Y:=(751756303/500000000000:ℝ)) (E:=(4301618881/250000000000:ℝ)) (C:=(769195621/3906250000:ℝ)) (L:=(740157/2500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n15754 N d hb hSeed) (n12063 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n15757 : subboxTail N d hb 5 ![8,8,10]≤(8603232137/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(258600685797/250000000000:ℝ)) (E:=(8603232137/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n15755 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n15904 : subboxTail N d hb 8 ![8,10,10]≤(592966667/250000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(1143935201/50000000000:ℝ)) (B:=(592966667/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n12221 N d hb hSeed) (by norm_num)

private theorem n15905 : subboxRatio N d hb 5 ![8,10,10]≤(261433302351/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(258600685797/250000000000:ℝ)) (P:=(261433302351/250000000000:ℝ)) (Y:=(592966667/250000000000:ℝ)) (E:=(1143935201/50000000000:ℝ)) (C:=(6896402327/31250000000:ℝ)) (L:=(523435097/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n15755 N d hb hSeed) (n15904 N d hb hSeed) (n12221 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n15908 : subboxTail N d hb 5 ![8,10,10]≤(18302859/800000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(261433302351/250000000000:ℝ)) (E:=(18302859/800000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n15905 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n16151 : subboxTail N d hb 8 ![10,10,10]≤(3815564467/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(3079457731/100000000000:ℝ)) (B:=(3815564467/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n12487 N d hb hSeed) (by norm_num)

private theorem n16152 : subboxRatio N d hb 5 ![10,10,10]≤(1061529048091/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(261433302351/250000000000:ℝ)) (P:=(1061529048091/1000000000000:ℝ)) (Y:=(3815564467/1000000000000:ℝ)) (E:=(3079457731/100000000000:ℝ)) (C:=(12426811289/50000000000:ℝ)) (L:=(948305991/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n15905 N d hb hSeed) (n16151 N d hb hSeed) (n12487 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n16156 : subboxTail N d hb 5 ![10,10,10]≤(384921207/12500000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1061529048091/1000000000000:ℝ)) (E:=(384921207/12500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n16152 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n16157 : subboxTail N d hb 6 ![10,10,10]≤(1918952409/125000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(384921207/12500000000:ℝ)) (B:=(1918952409/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n16156 N d hb hSeed) (by norm_num)

private theorem n16158 : subboxRatio N d hb 6 ![10,10,10]≤(1030938910759/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(1918952409/125000000000:ℝ)) (P:=(1030938910759/1000000000000:ℝ)) (n16157 N d hb hSeed) (by norm_num)

private theorem n16528 : subboxTail N d hb 10 ![10,10,12]≤(347149033/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(9649739177/500000000000:ℝ)) (B:=(347149033/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n12882 N d hb hSeed) (by norm_num)

private theorem n16529 : subboxRatio N d hb 6 ![10,10,12]≤(259645598347/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=9) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1030938910759/1000000000000:ℝ)) (P:=(259645598347/250000000000:ℝ)) (Y:=(347149033/250000000000:ℝ)) (E:=(2681132987/1000000000000:ℝ)) (C:=(134117421347/500000000000:ℝ)) (L:=(74493973/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n16158 N d hb hSeed) (n16528 N d hb hSeed) (n12891 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n16531 : subboxTail N d hb 6 ![10,10,12]≤(19298381267/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(259645598347/250000000000:ℝ)) (E:=(19298381267/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n16529 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n16540 : subboxTail N d hb 9 ![10,10,12]≤(4289447/1600000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=9) (Y:=(19298381267/1000000000000:ℝ)) (B:=(4289447/1600000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n16531 N d hb hSeed) (by norm_num)

private theorem n16927 : subboxTail N d hb 10 ![10,12,12]≤(202749963/100000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(24220130017/1000000000000:ℝ)) (B:=(202749963/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n13293 N d hb hSeed) (by norm_num)

private theorem n16928 : subboxRatio N d hb 6 ![10,12,12]≤(524203638639/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(259645598347/250000000000:ℝ)) (P:=(524203638639/500000000000:ℝ)) (Y:=(202749963/100000000000:ℝ)) (E:=(24220130017/1000000000000:ℝ)) (C:=(72332281767/250000000000:ℝ)) (L:=(293307349/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n16529 N d hb hSeed) (n16927 N d hb hSeed) (n13293 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n16932 : subboxTail N d hb 6 ![10,12,12]≤(12108917079/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(524203638639/500000000000:ℝ)) (E:=(12108917079/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n16928 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n17454 : subboxTail N d hb 10 ![12,12,12]≤(2997439809/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(1224927187/40000000000:ℝ)) (B:=(2997439809/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n13827 N d hb hSeed) (by norm_num)

private theorem n17455 : subboxRatio N d hb 6 ![12,12,12]≤(1061179227501/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(524203638639/500000000000:ℝ)) (P:=(1061179227501/1000000000000:ℝ)) (Y:=(2997439809/1000000000000:ℝ)) (E:=(1224927187/40000000000:ℝ)) (C:=(312860038341/1000000000000:ℝ)) (L:=(937779133/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n16928 N d hb hSeed) (n17454 N d hb hSeed) (n13827 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n17461 : subboxTail N d hb 6 ![12,12,12]≤(15309145447/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1061179227501/1000000000000:ℝ)) (E:=(15309145447/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n17455 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n17462 : subboxTail N d hb 7 ![12,12,12]≤(8562773177/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(15309145447/500000000000:ℝ)) (B:=(8562773177/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n17461 N d hb hSeed) (by norm_num)

private theorem n17463 : subboxRatio N d hb 7 ![12,12,12]≤(517272188523/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(8562773177/500000000000:ℝ)) (P:=(517272188523/500000000000:ℝ)) (n17462 N d hb hSeed) (by norm_num)

private theorem n17468 : subboxTail N d hb 8 ![12,12,12]≤(9578729883/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(15309145447/500000000000:ℝ)) (B:=(9578729883/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n17461 N d hb hSeed) (by norm_num)

private theorem n17469 : subboxRatio N d hb 8 ![12,12,12]≤(1019249211833/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(9578729883/1000000000000:ℝ)) (P:=(1019249211833/1000000000000:ℝ)) (n17468 N d hb hSeed) (by norm_num)

private theorem n17906 : subboxTail N d hb 12 ![12,12,14]≤(1305094837/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(2985621317/250000000000:ℝ)) (B:=(1305094837/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n14283 N d hb hSeed) (by norm_num)

private theorem n17907 : subboxRatio N d hb 7 ![12,12,14]≤(520775826711/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(517272188523/500000000000:ℝ)) (P:=(520775826711/500000000000:ℝ)) (Y:=(1305094837/1000000000000:ℝ)) (E:=(2985621317/250000000000:ℝ)) (C:=(330577795113/1000000000000:ℝ)) (L:=(431435373/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n17463 N d hb hSeed) (n17906 N d hb hSeed) (n14283 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n17913 : subboxTail N d hb 12 ![12,12,16]≤(819777403/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(1738043487/125000000000:ℝ)) (B:=(819777403/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n14628 N d hb hSeed) (by norm_num)

private theorem n17914 : subboxRatio N d hb 8 ![12,12,14]≤(511936452959/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1019249211833/1000000000000:ℝ)) (P:=(511936452959/500000000000:ℝ)) (Y:=(819777403/500000000000:ℝ)) (E:=(1738043487/125000000000:ℝ)) (C:=(68678002017/200000000000:ℝ)) (L:=(563006741/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n17469 N d hb hSeed) (n17913 N d hb hSeed) (n14628 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n17916 : subboxTail N d hb 8 ![12,12,14]≤(11938154137/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(511936452959/500000000000:ℝ)) (E:=(11938154137/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n17914 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n18255 : subboxRatio N d hb 8 ![12,12,16]≤(513895937331/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1019249211833/1000000000000:ℝ)) (P:=(513895937331/500000000000:ℝ)) (Y:=(819777403/500000000000:ℝ)) (E:=(1738043487/125000000000:ℝ)) (C:=(58958349513/500000000000:ℝ)) (L:=(19333089/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n17469 N d hb hSeed) (n17913 N d hb hSeed) (n14628 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n18258 : subboxTail N d hb 8 ![12,12,16]≤(13898621633/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(513895937331/500000000000:ℝ)) (E:=(13898621633/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n18255 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n18361 : subboxTail N d hb 12 ![12,14,14]≤(1807942599/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(12560136993/500000000000:ℝ)) (B:=(1807942599/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n14737 N d hb hSeed) (by norm_num)

private theorem n18362 : subboxRatio N d hb 7 ![12,14,14]≤(1050192384923/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(520775826711/500000000000:ℝ)) (P:=(1050192384923/1000000000000:ℝ)) (Y:=(1807942599/1000000000000:ℝ)) (E:=(12560136993/500000000000:ℝ)) (C:=(13961243369/40000000000:ℝ)) (L:=(126205633/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n17907 N d hb hSeed) (n18361 N d hb hSeed) (n14737 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n18367 : subboxTail N d hb 7 ![12,14,14]≤(25112018459/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1050192384923/1000000000000:ℝ)) (E:=(25112018459/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n18362 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n18717 : subboxRatio N d hb 7 ![14,14,14]≤(265232110157/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1050192384923/1000000000000:ℝ)) (P:=(265232110157/250000000000:ℝ)) (Y:=(1261150659/500000000000:ℝ)) (E:=(15252869983/500000000000:ℝ)) (C:=(184474425059/500000000000:ℝ)) (L:=(93060017/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n18362 N d hb hSeed) (n15346 N d hb hSeed) (n15101 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n18725 : subboxTail N d hb 7 ![14,14,14]≤(6098509161/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(265232110157/250000000000:ℝ)) (E:=(6098509161/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n18717 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n18726 : subboxTail N d hb 8 ![14,14,14]≤(9260190689/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(6098509161/200000000000:ℝ)) (B:=(9260190689/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n18725 N d hb hSeed) (by norm_num)

private theorem n18727 : subboxRatio N d hb 8 ![14,14,14]≤(1037383767283/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(9260190689/500000000000:ℝ)) (P:=(1037383767283/1000000000000:ℝ)) (n18726 N d hb hSeed) (by norm_num)

private theorem n18976 : subboxTail N d hb 14 ![14,14,16]≤(625119977/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(21935072311/1000000000000:ℝ)) (B:=(625119977/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n15362 N d hb hSeed) (by norm_num)

private theorem n18977 : subboxRatio N d hb 8 ![14,14,16]≤(1043825145679/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1037383767283/1000000000000:ℝ)) (P:=(1043825145679/1000000000000:ℝ)) (Y:=(625119977/500000000000:ℝ)) (E:=(21935072311/1000000000000:ℝ)) (C:=(384844042297/1000000000000:ℝ)) (L:=(481147397/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n18727 N d hb hSeed) (n18976 N d hb hSeed) (n15362 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n18979 : subboxTail N d hb 8 ![14,14,16]≤(5480776129/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1043825145679/1000000000000:ℝ)) (E:=(5480776129/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n18977 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n18983 : subboxTail N d hb 10 ![14,14,16]≤(8435825119/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=10) (Y:=(5480776129/250000000000:ℝ)) (B:=(8435825119/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n18979 N d hb hSeed) (by norm_num)

private theorem n19099 : subboxTail N d hb 14 ![14,16,16]≤(332197279/200000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(12900536193/500000000000:ℝ)) (B:=(332197279/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n15490 N d hb hSeed) (by norm_num)

private theorem n19100 : subboxRatio N d hb 8 ![14,16,16]≤(210306923831/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1043825145679/1000000000000:ℝ)) (P:=(210306923831/200000000000:ℝ)) (Y:=(332197279/200000000000:ℝ)) (E:=(12900536193/500000000000:ℝ)) (C:=(400783136157/1000000000000:ℝ)) (L:=(83211917/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n18977 N d hb hSeed) (n19099 N d hb hSeed) (n15490 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n19105 : subboxTail N d hb 8 ![14,16,16]≤(25784440649/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(210306923831/200000000000:ℝ)) (E:=(25784440649/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n19100 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n19227 : subboxTail N d hb 14 ![16,16,16]≤(1110379301/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(7614739793/250000000000:ℝ)) (B:=(1110379301/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n15621 N d hb hSeed) (by norm_num)

private theorem n19228 : subboxRatio N d hb 8 ![16,16,16]≤(1060814680773/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(210306923831/200000000000:ℝ)) (P:=(1060814680773/1000000000000:ℝ)) (Y:=(1110379301/500000000000:ℝ)) (E:=(7614739793/250000000000:ℝ)) (C:=(52220229693/125000000000:ℝ)) (L:=(463874097/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n19100 N d hb hSeed) (n19227 N d hb hSeed) (n15621 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n19236 : subboxTail N d hb 8 ![16,16,16]≤(15217753659/500000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1060814680773/1000000000000:ℝ)) (E:=(15217753659/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n19228 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n19369 : subboxTail N d hb 8 ![8,8,10]≤(1503511033/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(8603232137/500000000000:ℝ)) (B:=(1503511033/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n15757 N d hb hSeed) (by norm_num)

private theorem n19370 : subboxRatio N d hb 5 ![8,8,10]≤(517201370779/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1026129330649/1000000000000:ℝ)) (P:=(517201370779/500000000000:ℝ)) (Y:=(1503511033/1000000000000:ℝ)) (E:=(8603232137/500000000000:ℝ)) (C:=(24614253433/125000000000:ℝ)) (L:=(74015603/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n19369 N d hb hSeed) (n15757 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n19372 : subboxTail N d hb 5 ![8,8,10]≤(8603231729/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(517201370779/500000000000:ℝ)) (E:=(8603231729/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n19370 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n19505 : subboxTail N d hb 8 ![8,10,10]≤(2371845059/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(18302859/800000000:ℝ)) (B:=(2371845059/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n15908 N d hb hSeed) (by norm_num)

private theorem n19506 : subboxRatio N d hb 5 ![8,10,10]≤(209146637079/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(517201370779/500000000000:ℝ)) (P:=(209146637079/200000000000:ℝ)) (Y:=(2371845059/1000000000000:ℝ)) (E:=(18302859/800000000:ℝ)) (C:=(220684371799/1000000000000:ℝ)) (L:=(32714321/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n19370 N d hb hSeed) (n19505 N d hb hSeed) (n15908 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n19509 : subboxTail N d hb 5 ![8,10,10]≤(11439280863/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(209146637079/200000000000:ℝ)) (E:=(11439280863/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n19506 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n19741 : subboxTail N d hb 8 ![10,10,10]≤(3815389863/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(384921207/12500000000:ℝ)) (B:=(3815389863/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n16156 N d hb hSeed) (by norm_num)

private theorem n19742 : subboxRatio N d hb 5 ![10,10,10]≤(21230576887/20000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(209146637079/200000000000:ℝ)) (P:=(21230576887/20000000000:ℝ)) (Y:=(3815389863/1000000000000:ℝ)) (E:=(384921207/12500000000:ℝ)) (C:=(248533382407/1000000000000:ℝ)) (L:=(948251747/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n19506 N d hb hSeed) (n19741 N d hb hSeed) (n16156 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n19746 : subboxTail N d hb 5 ![10,10,10]≤(30793594399/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(21230576887/20000000000:ℝ)) (E:=(30793594399/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n19742 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n19747 : subboxTail N d hb 6 ![10,10,10]≤(3837889539/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(30793594399/1000000000000:ℝ)) (B:=(3837889539/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n19746 N d hb hSeed) (by norm_num)

private theorem n19748 : subboxRatio N d hb 6 ![10,10,10]≤(20618775733/20000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(3837889539/250000000000:ℝ)) (P:=(20618775733/20000000000:ℝ)) (n19747 N d hb hSeed) (by norm_num)

private theorem n20096 : subboxTail N d hb 10 ![10,10,12]≤(21694759/15625000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(19298381267/1000000000000:ℝ)) (B:=(21694759/15625000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n16531 N d hb hSeed) (by norm_num)

private theorem n20097 : subboxRatio N d hb 6 ![10,10,12]≤(207716424717/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=9) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(20618775733/20000000000:ℝ)) (P:=(207716424717/200000000000:ℝ)) (Y:=(21694759/15625000000:ℝ)) (E:=(4289447/1600000000:ℝ)) (C:=(268229760119/1000000000000:ℝ)) (L:=(290959/781250000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n19748 N d hb hSeed) (n20096 N d hb hSeed) (n16540 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n20099 : subboxTail N d hb 6 ![10,10,12]≤(3859649243/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(207716424717/200000000000:ℝ)) (E:=(3859649243/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n20097 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n20474 : subboxTail N d hb 10 ![10,12,12]≤(81087173/40000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(12108917079/500000000000:ℝ)) (B:=(81087173/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n16932 N d hb hSeed) (by norm_num)

private theorem n20475 : subboxRatio N d hb 6 ![10,12,12]≤(65525416551/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(207716424717/200000000000:ℝ)) (P:=(65525416551/62500000000:ℝ)) (Y:=(81087173/40000000000:ℝ)) (E:=(12108917079/500000000000:ℝ)) (C:=(36164998107/125000000000:ℝ)) (L:=(586503491/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n20097 N d hb hSeed) (n20474 N d hb hSeed) (n16932 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n20479 : subboxTail N d hb 6 ![10,12,12]≤(6054381847/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(65525416551/62500000000:ℝ)) (E:=(6054381847/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n20475 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n20985 : subboxTail N d hb 10 ![12,12,12]≤(2996642317/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(15309145447/500000000000:ℝ)) (B:=(2996642317/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n17461 N d hb hSeed) (by norm_num)

private theorem n20986 : subboxRatio N d hb 6 ![12,12,12]≤(530588894253/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(65525416551/62500000000:ℝ)) (P:=(530588894253/500000000000:ℝ)) (Y:=(2996642317/1000000000000:ℝ)) (E:=(15309145447/500000000000:ℝ)) (C:=(39105423601/125000000000:ℝ)) (L:=(937479737/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n20475 N d hb hSeed) (n20985 N d hb hSeed) (n17461 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n20992 : subboxTail N d hb 6 ![12,12,12]≤(30617569371/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(530588894253/500000000000:ℝ)) (E:=(30617569371/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n20986 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n20993 : subboxTail N d hb 7 ![12,12,12]≤(17125075529/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(30617569371/1000000000000:ℝ)) (B:=(17125075529/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n20992 N d hb hSeed) (by norm_num)

private theorem n20994 : subboxRatio N d hb 7 ![12,12,12]≤(103454341927/100000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(17125075529/1000000000000:ℝ)) (P:=(103454341927/100000000000:ℝ)) (n20993 N d hb hSeed) (by norm_num)

private theorem n20999 : subboxTail N d hb 8 ![12,12,12]≤(9578428919/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(30617569371/1000000000000:ℝ)) (B:=(9578428919/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n20992 N d hb hSeed) (by norm_num)

private theorem n21000 : subboxRatio N d hb 8 ![12,12,12]≤(1019248604139/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(9578428919/1000000000000:ℝ)) (P:=(1019248604139/1000000000000:ℝ)) (n20999 N d hb hSeed) (by norm_num)

private theorem n21434 : subboxTail N d hb 12 ![12,12,14]≤(1304384931/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11938154137/1000000000000:ℝ)) (B:=(1304384931/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n17916 N d hb hSeed) (by norm_num)

private theorem n21435 : subboxRatio N d hb 7 ![12,12,14]≤(1041549951969/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(103454341927/100000000000:ℝ)) (P:=(1041549951969/1000000000000:ℝ)) (Y:=(1304384931/1000000000000:ℝ)) (E:=(11938154137/1000000000000:ℝ)) (C:=(330547818661/1000000000000:ℝ)) (L:=(431161593/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n20994 N d hb hSeed) (n21434 N d hb hSeed) (n17916 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n21441 : subboxTail N d hb 12 ![12,12,16]≤(1638542077/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(13898621633/1000000000000:ℝ)) (B:=(1638542077/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n18258 N d hb hSeed) (by norm_num)

private theorem n21442 : subboxRatio N d hb 8 ![12,12,14]≤(204774280227/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1019248604139/1000000000000:ℝ)) (P:=(204774280227/200000000000:ℝ)) (Y:=(1638542077/1000000000000:ℝ)) (E:=(13898621633/1000000000000:ℝ)) (C:=(343354649803/1000000000000:ℝ)) (L:=(562601041/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n21000 N d hb hSeed) (n21441 N d hb hSeed) (n18258 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n21444 : subboxTail N d hb 8 ![12,12,14]≤(746087589/62500000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(204774280227/200000000000:ℝ)) (E:=(746087589/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n21442 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n21780 : subboxRatio N d hb 8 ![12,12,16]≤(1027789835653/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1019248604139/1000000000000:ℝ)) (P:=(1027789835653/1000000000000:ℝ)) (Y:=(1638542077/1000000000000:ℝ)) (E:=(13898621633/1000000000000:ℝ)) (C:=(117892415541/1000000000000:ℝ)) (L:=(193171683/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n21000 N d hb hSeed) (n21441 N d hb hSeed) (n18258 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n21783 : subboxTail N d hb 8 ![12,12,16]≤(6948800769/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1027789835653/1000000000000:ℝ)) (E:=(6948800769/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n21780 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n21886 : subboxTail N d hb 12 ![12,14,14]≤(903462077/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(25112018459/1000000000000:ℝ)) (B:=(903462077/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n18367 N d hb hSeed) (by norm_num)

private theorem n21887 : subboxRatio N d hb 7 ![12,14,14]≤(105018957309/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1041549951969/1000000000000:ℝ)) (P:=(105018957309/100000000000:ℝ)) (Y:=(903462077/500000000000:ℝ)) (E:=(25112018459/1000000000000:ℝ)) (C:=(43624788413/125000000000:ℝ)) (L:=(630613471/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n21435 N d hb hSeed) (n21886 N d hb hSeed) (n18367 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n21892 : subboxTail N d hb 7 ![12,14,14]≤(25110609881/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(105018957309/100000000000:ℝ)) (E:=(25110609881/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n21887 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n21901 : subboxTail N d hb 9 ![12,14,14]≤(4381709947/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=9) (Y:=(25110609881/1000000000000:ℝ)) (B:=(4381709947/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n21892 N d hb hSeed) (by norm_num)

private theorem n22241 : subboxTail N d hb 12 ![14,14,14]≤(31505393/12500000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(6098509161/200000000000:ℝ)) (B:=(31505393/12500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n18725 N d hb hSeed) (by norm_num)

private theorem n22242 : subboxRatio N d hb 7 ![14,14,14]≤(106092367107/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(105018957309/100000000000:ℝ)) (P:=(106092367107/100000000000:ℝ)) (Y:=(31505393/12500000000:ℝ)) (E:=(6098509161/200000000000:ℝ)) (C:=(184451625031/500000000000:ℝ)) (L:=(929795349/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n21887 N d hb hSeed) (n22241 N d hb hSeed) (n18725 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n22250 : subboxTail N d hb 7 ![14,14,14]≤(15245077183/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(106092367107/100000000000:ℝ)) (E:=(15245077183/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n22242 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n22251 : subboxTail N d hb 8 ![14,14,14]≤(1851872139/100000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(15245077183/500000000000:ℝ)) (B:=(1851872139/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n22250 N d hb hSeed) (by norm_num)

private theorem n22252 : subboxRatio N d hb 8 ![14,14,14]≤(518690192911/500000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(1851872139/100000000000:ℝ)) (P:=(518690192911/500000000000:ℝ)) (n22251 N d hb hSeed) (by norm_num)

private theorem n22501 : subboxTail N d hb 14 ![14,14,16]≤(1249046467/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(5480776129/250000000000:ℝ)) (B:=(1249046467/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n18979 N d hb hSeed) (by norm_num)

private theorem n22502 : subboxRatio N d hb 8 ![14,14,16]≤(1043820382801/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=10) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(518690192911/500000000000:ℝ)) (P:=(1043820382801/1000000000000:ℝ)) (Y:=(1249046467/1000000000000:ℝ)) (E:=(8435825119/1000000000000:ℝ)) (C:=(384791538749/1000000000000:ℝ)) (L:=(30038907/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n22252 N d hb hSeed) (n22501 N d hb hSeed) (n18983 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n22504 : subboxTail N d hb 8 ![14,14,16]≤(21920719641/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1043820382801/1000000000000:ℝ)) (E:=(21920719641/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n22502 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n22514 : subboxTail N d hb 12 ![14,14,16]≤(3245504469/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(21920719641/1000000000000:ℝ)) (B:=(3245504469/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n22504 N d hb hSeed) (by norm_num)

private theorem n22624 : subboxTail N d hb 14 ![14,16,16]≤(1659113131/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(25784440649/1000000000000:ℝ)) (B:=(1659113131/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n19105 N d hb hSeed) (by norm_num)

private theorem n22625 : subboxRatio N d hb 8 ![14,16,16]≤(1051527789773/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1043820382801/1000000000000:ℝ)) (P:=(1051527789773/1000000000000:ℝ)) (Y:=(1659113131/1000000000000:ℝ)) (E:=(25784440649/1000000000000:ℝ)) (C:=(400718532911/1000000000000:ℝ)) (L:=(664837379/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n22502 N d hb hSeed) (n22624 N d hb hSeed) (n19105 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n22630 : subboxTail N d hb 8 ![14,16,16]≤(12890509571/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1051527789773/1000000000000:ℝ)) (E:=(12890509571/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n22625 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n22752 : subboxTail N d hb 14 ![16,16,16]≤(2217767191/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(15217753659/500000000000:ℝ)) (B:=(2217767191/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n19236 N d hb hSeed) (by norm_num)

private theorem n22753 : subboxRatio N d hb 8 ![16,16,16]≤(1060804701803/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1051527789773/1000000000000:ℝ)) (P:=(1060804701803/1000000000000:ℝ)) (Y:=(2217767191/1000000000000:ℝ)) (E:=(15217753659/500000000000:ℝ)) (C:=(208840700233/500000000000:ℝ)) (L:=(463160053/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n22625 N d hb hSeed) (n22752 N d hb hSeed) (n19236 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n22761 : subboxTail N d hb 8 ![16,16,16]≤(1901906497/62500000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1060804701803/1000000000000:ℝ)) (E:=(1901906497/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n22753 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n22894 : subboxTail N d hb 8 ![8,8,10]≤(1503510919/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(8603231729/500000000000:ℝ)) (B:=(1503510919/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n19372 N d hb hSeed) (by norm_num)

private theorem n22895 : subboxRatio N d hb 5 ![8,8,10]≤(3232508567/3125000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1026129330649/1000000000000:ℝ)) (P:=(3232508567/3125000000:ℝ)) (Y:=(1503510919/1000000000000:ℝ)) (E:=(8603231729/500000000000:ℝ)) (C:=(24614252967/125000000000:ℝ)) (L:=(18503899/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n22894 N d hb hSeed) (n19372 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n22897 : subboxTail N d hb 5 ![8,8,10]≤(17206463399/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(3232508567/3125000000:ℝ)) (E:=(17206463399/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n22895 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n23019 : subboxTail N d hb 8 ![8,10,10]≤(474368613/200000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(11439280863/500000000000:ℝ)) (B:=(474368613/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n19509 N d hb hSeed) (by norm_num)

private theorem n23020 : subboxRatio N d hb 5 ![8,10,10]≤(52286659161/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(3232508567/3125000000:ℝ)) (P:=(52286659161/50000000000:ℝ)) (Y:=(474368613/200000000000:ℝ)) (E:=(11439280863/500000000000:ℝ)) (C:=(44136865087/200000000000:ℝ)) (L:=(261714293/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n22895 N d hb hSeed) (n23019 N d hb hSeed) (n19509 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n23023 : subboxTail N d hb 5 ![8,10,10]≤(22878560637/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(52286659161/50000000000:ℝ)) (E:=(22878560637/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n23020 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n23239 : subboxTail N d hb 8 ![10,10,10]≤(3815369611/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(30793594399/1000000000000:ℝ)) (B:=(3815369611/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n19746 N d hb hSeed) (by norm_num)

private theorem n23240 : subboxRatio N d hb 5 ![10,10,10]≤(1061528821491/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(52286659161/50000000000:ℝ)) (P:=(1061528821491/1000000000000:ℝ)) (Y:=(3815369611/1000000000000:ℝ)) (E:=(30793594399/1000000000000:ℝ)) (C:=(124266526311/500000000000:ℝ)) (L:=(59265341/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n23020 N d hb hSeed) (n23239 N d hb hSeed) (n19746 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n23244 : subboxTail N d hb 5 ![10,10,10]≤(30793582937/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1061528821491/1000000000000:ℝ)) (E:=(30793582937/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n23240 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n23245 : subboxTail N d hb 6 ![10,10,10]≤(15351551299/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(30793582937/1000000000000:ℝ)) (B:=(15351551299/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n23244 N d hb hSeed) (by norm_num)

private theorem n23246 : subboxRatio N d hb 6 ![10,10,10]≤(515469386363/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(15351551299/1000000000000:ℝ)) (P:=(515469386363/500000000000:ℝ)) (n23245 N d hb hSeed) (by norm_num)

private theorem n23571 : subboxTail N d hb 10 ![10,10,12]≤(1388448381/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(3859649243/200000000000:ℝ)) (B:=(1388448381/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n20099 N d hb hSeed) (by norm_num)

private theorem n23572 : subboxRatio N d hb 6 ![10,10,12]≤(1038582092009/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(515469386363/500000000000:ℝ)) (P:=(1038582092009/1000000000000:ℝ)) (Y:=(1388448381/1000000000000:ℝ)) (E:=(3859649243/200000000000:ℝ)) (C:=(268229134159/1000000000000:ℝ)) (L:=(372422307/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n23246 N d hb hSeed) (n23571 N d hb hSeed) (n20099 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n23574 : subboxTail N d hb 6 ![10,10,12]≤(19298230409/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(1038582092009/1000000000000:ℝ)) (E:=(19298230409/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n23572 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n23928 : subboxTail N d hb 10 ![10,12,12]≤(2027136527/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(6054381847/250000000000:ℝ)) (B:=(2027136527/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n20479 N d hb hSeed) (by norm_num)

private theorem n23929 : subboxRatio N d hb 6 ![10,12,12]≤(1048406588401/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1038582092009/1000000000000:ℝ)) (P:=(1048406588401/1000000000000:ℝ)) (Y:=(2027136527/1000000000000:ℝ)) (E:=(6054381847/250000000000:ℝ)) (C:=(289318763187/1000000000000:ℝ)) (L:=(73311079/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n23572 N d hb hSeed) (n23928 N d hb hSeed) (n20479 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n23933 : subboxTail N d hb 6 ![10,12,12]≤(24217489113/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1048406588401/1000000000000:ℝ)) (E:=(24217489113/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n23929 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n24415 : subboxTail N d hb 10 ![12,12,12]≤(187282789/62500000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(30617569371/1000000000000:ℝ)) (B:=(187282789/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n20992 N d hb hSeed) (by norm_num)

private theorem n24416 : subboxRatio N d hb 6 ![12,12,12]≤(1061177593109/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1048406588401/1000000000000:ℝ)) (P:=(1061177593109/1000000000000:ℝ)) (Y:=(187282789/62500000000:ℝ)) (E:=(30617569371/1000000000000:ℝ)) (C:=(156420465689/500000000000:ℝ)) (L:=(468717777/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n23929 N d hb hSeed) (n24415 N d hb hSeed) (n20992 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n24422 : subboxTail N d hb 6 ![12,12,12]≤(30617471397/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1061177593109/1000000000000:ℝ)) (E:=(30617471397/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n24416 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n24423 : subboxTail N d hb 7 ![12,12,12]≤(17125011597/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(30617471397/1000000000000:ℝ)) (B:=(17125011597/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n24422 N d hb hSeed) (by norm_num)

private theorem n24424 : subboxRatio N d hb 7 ![12,12,12]≤(1034543289217/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(17125011597/1000000000000:ℝ)) (P:=(1034543289217/1000000000000:ℝ)) (n24423 N d hb hSeed) (by norm_num)

private theorem n24429 : subboxTail N d hb 8 ![12,12,12]≤(2394597013/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(30617471397/1000000000000:ℝ)) (B:=(2394597013/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n24422 N d hb hSeed) (by norm_num)

private theorem n24430 : subboxRatio N d hb 8 ![12,12,12]≤(509624260811/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(2394597013/250000000000:ℝ)) (P:=(509624260811/500000000000:ℝ)) (n24429 N d hb hSeed) (by norm_num)

private theorem n24849 : subboxTail N d hb 12 ![12,12,14]≤(1304261569/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(746087589/62500000000:ℝ)) (B:=(1304261569/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n21444 N d hb hSeed) (by norm_num)

private theorem n24850 : subboxRatio N d hb 7 ![12,12,14]≤(520774849517/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1034543289217/1000000000000:ℝ)) (P:=(520774849517/500000000000:ℝ)) (Y:=(1304261569/1000000000000:ℝ)) (E:=(746087589/62500000000:ℝ)) (C:=(82635652057/250000000000:ℝ)) (L:=(21555701/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n24424 N d hb hSeed) (n24849 N d hb hSeed) (n21444 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n24856 : subboxTail N d hb 12 ![12,12,16]≤(204795211/125000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(6948800769/500000000000:ℝ)) (B:=(204795211/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n21783 N d hb hSeed) (by norm_num)

private theorem n24857 : subboxRatio N d hb 8 ![12,12,14]≤(511935581623/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(509624260811/500000000000:ℝ)) (P:=(511935581623/500000000000:ℝ)) (Y:=(204795211/125000000000:ℝ)) (E:=(6948800769/500000000000:ℝ)) (C:=(343348349453/1000000000000:ℝ)) (L:=(562528781/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n24430 N d hb hSeed) (n24856 N d hb hSeed) (n21783 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n24859 : subboxTail N d hb 8 ![12,12,14]≤(11937282429/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(511935581623/500000000000:ℝ)) (E:=(11937282429/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n24857 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n25191 : subboxRatio N d hb 8 ![12,12,16]≤(1027789507047/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(509624260811/500000000000:ℝ)) (P:=(1027789507047/1000000000000:ℝ)) (Y:=(204795211/125000000000:ℝ)) (E:=(6948800769/500000000000:ℝ)) (C:=(117888089073/1000000000000:ℝ)) (L:=(6035729/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n24430 N d hb hSeed) (n24856 N d hb hSeed) (n21783 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n25194 : subboxTail N d hb 8 ![12,12,16]≤(13897437139/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1027789507047/1000000000000:ℝ)) (E:=(13897437139/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n25191 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n25297 : subboxTail N d hb 12 ![12,14,14]≤(1806750409/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(25110609881/1000000000000:ℝ)) (B:=(1806750409/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n21892 N d hb hSeed) (by norm_num)

private theorem n25298 : subboxRatio N d hb 7 ![12,14,14]≤(210037827461/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=9) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(520774849517/500000000000:ℝ)) (P:=(210037827461/200000000000:ℝ)) (Y:=(1806750409/1000000000000:ℝ)) (E:=(4381709947/500000000000:ℝ)) (C:=(10906022317/31250000000:ℝ)) (L:=(630542729/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n24850 N d hb hSeed) (n25297 N d hb hSeed) (n21901 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n25303 : subboxTail N d hb 7 ![12,14,14]≤(3138798947/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(210037827461/200000000000:ℝ)) (E:=(3138798947/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n25298 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n25652 : subboxTail N d hb 12 ![14,14,14]≤(2520092587/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(15245077183/500000000000:ℝ)) (B:=(2520092587/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n22250 N d hb hSeed) (by norm_num)

private theorem n25653 : subboxRatio N d hb 7 ![14,14,14]≤(265230723419/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(210037827461/200000000000:ℝ)) (P:=(265230723419/250000000000:ℝ)) (Y:=(2520092587/1000000000000:ℝ)) (E:=(15245077183/500000000000:ℝ)) (C:=(184447491781/500000000000:ℝ)) (L:=(929649513/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n25298 N d hb hSeed) (n25652 N d hb hSeed) (n22250 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n25661 : subboxTail N d hb 7 ![14,14,14]≤(3811220573/125000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(265230723419/250000000000:ℝ)) (E:=(3811220573/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n25653 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n25662 : subboxTail N d hb 8 ![14,14,14]≤(18518450829/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(3811220573/125000000000:ℝ)) (B:=(18518450829/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n25661 N d hb hSeed) (by norm_num)

private theorem n25663 : subboxRatio N d hb 8 ![14,14,14]≤(25934495867/25000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(18518450829/1000000000000:ℝ)) (P:=(25934495867/25000000000:ℝ)) (n25662 N d hb hSeed) (by norm_num)

private theorem n25912 : subboxTail N d hb 14 ![14,14,16]≤(624404347/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(21920719641/1000000000000:ℝ)) (B:=(624404347/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n22504 N d hb hSeed) (by norm_num)

private theorem n25913 : subboxRatio N d hb 8 ![14,14,16]≤(1043819574811/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=12) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(25934495867/25000000000:ℝ)) (P:=(1043819574811/1000000000000:ℝ)) (Y:=(624404347/500000000000:ℝ)) (E:=(3245504469/1000000000000:ℝ)) (C:=(192390536807/500000000000:ℝ)) (L:=(9610359/20000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n25663 N d hb hSeed) (n25912 N d hb hSeed) (n22514 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n25915 : subboxTail N d hb 8 ![14,14,16]≤(2740039383/125000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1043819574811/1000000000000:ℝ)) (E:=(2740039383/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n25913 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n26035 : subboxTail N d hb 14 ![14,16,16]≤(1658727873/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(12890509571/500000000000:ℝ)) (B:=(1658727873/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n22630 N d hb hSeed) (by norm_num)

private theorem n26036 : subboxRatio N d hb 8 ![14,16,16]≤(1051526582721/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1043819574811/1000000000000:ℝ)) (P:=(1051526582721/1000000000000:ℝ)) (Y:=(1658727873/1000000000000:ℝ)) (E:=(12890509571/500000000000:ℝ)) (C:=(400705238791/1000000000000:ℝ)) (L:=(166165237/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n25913 N d hb hSeed) (n26035 N d hb hSeed) (n22630 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n26041 : subboxTail N d hb 8 ![14,16,16]≤(25780414411/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1051526582721/1000000000000:ℝ)) (E:=(25780414411/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n26036 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n26163 : subboxTail N d hb 14 ![16,16,16]≤(277141151/125000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(1901906497/62500000000:ℝ)) (B:=(277141151/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n22761 N d hb hSeed) (by norm_num)

private theorem n26164 : subboxRatio N d hb 8 ![16,16,16]≤(1060802861153/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1051526582721/1000000000000:ℝ)) (P:=(1060802861153/1000000000000:ℝ)) (Y:=(277141151/125000000000:ℝ)) (E:=(1901906497/62500000000:ℝ)) (C:=(208832116741/500000000000:ℝ)) (L:=(926015571/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n26036 N d hb hSeed) (n26163 N d hb hSeed) (n22761 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n26172 : subboxTail N d hb 8 ![16,16,16]≤(7607395267/250000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1060802861153/1000000000000:ℝ)) (E:=(7607395267/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n26164 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n26305 : subboxTail N d hb 8 ![8,8,10]≤(1503510911/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(17206463399/1000000000000:ℝ)) (B:=(1503510911/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n22897 N d hb hSeed) (by norm_num)

private theorem n26306 : subboxRatio N d hb 5 ![8,8,10]≤(129300342679/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(1026129330649/1000000000000:ℝ)) (P:=(129300342679/125000000000:ℝ)) (Y:=(1503510911/1000000000000:ℝ)) (E:=(17206463399/1000000000000:ℝ)) (C:=(3076781617/15625000000:ℝ)) (L:=(148031191/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n26305 N d hb hSeed) (n22897 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n26414 : subboxTail N d hb 8 ![8,10,10]≤(592960721/250000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(22878560637/1000000000000:ℝ)) (B:=(592960721/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n23023 N d hb hSeed) (by norm_num)

private theorem n26415 : subboxRatio N d hb 5 ![8,10,10]≤(522866591513/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(129300342679/125000000000:ℝ)) (P:=(522866591513/500000000000:ℝ)) (Y:=(592960721/250000000000:ℝ)) (E:=(22878560637/1000000000000:ℝ)) (C:=(220684321211/1000000000000:ℝ)) (L:=(65428567/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n26306 N d hb hSeed) (n26414 N d hb hSeed) (n23023 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n26418 : subboxTail N d hb 5 ![8,10,10]≤(1143928027/50000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(522866591513/500000000000:ℝ)) (E:=(1143928027/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n26415 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n26612 : subboxTail N d hb 8 ![10,10,10]≤(3815367339/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(30793582937/1000000000000:ℝ)) (B:=(3815367339/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n23244 N d hb hSeed) (by norm_num)

private theorem n26613 : subboxRatio N d hb 5 ![10,10,10]≤(106152881899/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(522866591513/500000000000:ℝ)) (P:=(106152881899/100000000000:ℝ)) (Y:=(3815367339/1000000000000:ℝ)) (E:=(30793582937/1000000000000:ℝ)) (C:=(248533015629/1000000000000:ℝ)) (L:=(3792979/4000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n26415 N d hb hSeed) (n26612 N d hb hSeed) (n23244 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n26617 : subboxTail N d hb 5 ![10,10,10]≤(30793581683/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(106152881899/100000000000:ℝ)) (E:=(30793581683/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n26613 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n26618 : subboxTail N d hb 6 ![10,10,10]≤(3837887637/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(30793581683/1000000000000:ℝ)) (B:=(3837887637/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n26617 N d hb hSeed) (by norm_num)

private theorem n26619 : subboxRatio N d hb 6 ![10,10,10]≤(1030938771201/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(3837887637/250000000000:ℝ)) (P:=(1030938771201/1000000000000:ℝ)) (n26618 N d hb hSeed) (by norm_num)

private theorem n26922 : subboxTail N d hb 10 ![10,10,12]≤(694223243/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(19298230409/1000000000000:ℝ)) (B:=(694223243/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n23574 N d hb hSeed) (by norm_num)

private theorem n26923 : subboxRatio N d hb 6 ![10,10,12]≤(25964552211/25000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1030938771201/1000000000000:ℝ)) (P:=(25964552211/25000000000:ℝ)) (Y:=(694223243/500000000000:ℝ)) (E:=(19298230409/1000000000000:ℝ)) (C:=(1676431631/6250000000:ℝ)) (L:=(372421697/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n26619 N d hb hSeed) (n26922 N d hb hSeed) (n23574 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n26925 : subboxTail N d hb 6 ![10,10,12]≤(19298228623/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(25964552211/25000000000:ℝ)) (E:=(19298228623/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n26923 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n27252 : subboxTail N d hb 10 ![10,12,12]≤(506782797/250000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(24217489113/1000000000000:ℝ)) (B:=(506782797/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n23933 N d hb hSeed) (by norm_num)

private theorem n27253 : subboxRatio N d hb 6 ![10,12,12]≤(262101644829/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(25964552211/25000000000:ℝ)) (P:=(262101644829/250000000000:ℝ)) (Y:=(506782797/250000000000:ℝ)) (E:=(24217489113/1000000000000:ℝ)) (C:=(289318610817/1000000000000:ℝ)) (L:=(586486779/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n26923 N d hb hSeed) (n27252 N d hb hSeed) (n23933 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n27257 : subboxTail N d hb 6 ![10,12,12]≤(24217484563/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(262101644829/250000000000:ℝ)) (E:=(24217484563/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n27253 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n27707 : subboxTail N d hb 10 ![12,12,12]≤(2996508643/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(30617471397/1000000000000:ℝ)) (B:=(2996508643/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n24422 N d hb hSeed) (by norm_num)

private theorem n27708 : subboxRatio N d hb 6 ![12,12,12]≤(212235513629/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(262101644829/250000000000:ℝ)) (P:=(212235513629/200000000000:ℝ)) (Y:=(2996508643/1000000000000:ℝ)) (E:=(30617471397/1000000000000:ℝ)) (C:=(78210149423/250000000000:ℝ)) (L:=(468714777/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n27253 N d hb hSeed) (n27707 N d hb hSeed) (n24422 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n27714 : subboxTail N d hb 6 ![12,12,12]≤(95679559/3125000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(212235513629/200000000000:ℝ)) (E:=(95679559/3125000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n27708 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n27715 : subboxTail N d hb 7 ![12,12,12]≤(17125003429/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(95679559/3125000000:ℝ)) (B:=(17125003429/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n27714 N d hb hSeed) (by norm_num)

private theorem n27716 : subboxRatio N d hb 7 ![12,12,12]≤(1034543272601/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(17125003429/1000000000000:ℝ)) (P:=(1034543272601/1000000000000:ℝ)) (n27715 N d hb hSeed) (by norm_num)

private theorem n27721 : subboxTail N d hb 8 ![12,12,12]≤(9578382831/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(95679559/3125000000:ℝ)) (B:=(9578382831/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n27714 N d hb hSeed) (by norm_num)

private theorem n27722 : subboxRatio N d hb 8 ![12,12,12]≤(25481212777/25000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(9578382831/1000000000000:ℝ)) (P:=(25481212777/25000000000:ℝ)) (n27721 N d hb hSeed) (by norm_num)

private theorem n27727 : subboxTail N d hb 9 ![12,12,12]≤(2678697789/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=9) (Y:=(95679559/3125000000:ℝ)) (B:=(2678697789/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n27714 N d hb hSeed) (by norm_num)

private theorem n28122 : subboxTail N d hb 12 ![12,12,14]≤(1304242067/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11937282429/1000000000000:ℝ)) (B:=(1304242067/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n24859 N d hb hSeed) (by norm_num)

private theorem n28123 : subboxRatio N d hb 7 ![12,12,14]≤(1041549663679/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1034543272601/1000000000000:ℝ)) (P:=(1041549663679/1000000000000:ℝ)) (Y:=(1304242067/1000000000000:ℝ)) (E:=(11937282429/1000000000000:ℝ)) (C:=(165270892231/500000000000:ℝ)) (L:=(862213/2000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n27716 N d hb hSeed) (n28122 N d hb hSeed) (n24859 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n28129 : subboxTail N d hb 12 ![12,12,16]≤(1638332617/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(13897437139/1000000000000:ℝ)) (B:=(1638332617/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n25194 N d hb hSeed) (by norm_num)

private theorem n28130 : subboxRatio N d hb 8 ![12,12,14]≤(1023871128139/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(25481212777/25000000000:ℝ)) (P:=(1023871128139/1000000000000:ℝ)) (Y:=(1638332617/1000000000000:ℝ)) (E:=(13897437139/1000000000000:ℝ)) (C:=(343347334049/1000000000000:ℝ)) (L:=(35157321/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n27722 N d hb hSeed) (n28129 N d hb hSeed) (n25194 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n28132 : subboxTail N d hb 8 ![12,12,14]≤(11937264867/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1023871128139/1000000000000:ℝ)) (E:=(11937264867/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n28130 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n28452 : subboxRatio N d hb 8 ![12,12,16]≤(205557891559/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(25481212777/25000000000:ℝ)) (P:=(205557891559/200000000000:ℝ)) (Y:=(1638332617/1000000000000:ℝ)) (E:=(13897437139/1000000000000:ℝ)) (C:=(117887391799/1000000000000:ℝ)) (L:=(193138759/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n27722 N d hb hSeed) (n28129 N d hb hSeed) (n25194 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n28455 : subboxTail N d hb 8 ![12,12,16]≤(13897412499/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(205557891559/200000000000:ℝ)) (E:=(13897412499/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n28452 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n28554 : subboxTail N d hb 12 ![12,14,14]≤(903361741/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(3138798947/125000000000:ℝ)) (B:=(903361741/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n25303 N d hb hSeed) (by norm_num)

private theorem n28555 : subboxRatio N d hb 7 ![12,14,14]≤(105018907429/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1041549663679/1000000000000:ℝ)) (P:=(105018907429/100000000000:ℝ)) (Y:=(903361741/500000000000:ℝ)) (E:=(3138798947/125000000000:ℝ)) (C:=(87247961807/250000000000:ℝ)) (L:=(126106353/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n28123 N d hb hSeed) (n28554 N d hb hSeed) (n25303 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n28560 : subboxTail N d hb 7 ![12,14,14]≤(25110360009/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(105018907429/100000000000:ℝ)) (E:=(25110360009/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n28555 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n28904 : subboxTail N d hb 12 ![14,14,14]≤(2520037359/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(3811220573/125000000000:ℝ)) (B:=(2520037359/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n25661 N d hb hSeed) (by norm_num)

private theorem n28905 : subboxRatio N d hb 7 ![14,14,14]≤(212184555283/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(105018907429/100000000000:ℝ)) (P:=(212184555283/200000000000:ℝ)) (Y:=(2520037359/1000000000000:ℝ)) (E:=(3811220573/125000000000:ℝ)) (C:=(368893636159/1000000000000:ℝ)) (L:=(58101609/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n28555 N d hb hSeed) (n28904 N d hb hSeed) (n25661 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n28913 : subboxTail N d hb 7 ![14,14,14]≤(30489705789/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(212184555283/200000000000:ℝ)) (E:=(30489705789/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n28905 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n28914 : subboxTail N d hb 8 ![14,14,14]≤(9259205009/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(30489705789/1000000000000:ℝ)) (B:=(9259205009/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n28913 N d hb hSeed) (by norm_num)

private theorem n28915 : subboxRatio N d hb 8 ![14,14,14]≤(518689875773/500000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(9259205009/500000000000:ℝ)) (P:=(518689875773/500000000000:ℝ)) (n28914 N d hb hSeed) (by norm_num)

private theorem n29164 : subboxTail N d hb 14 ![14,14,16]≤(1248768359/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(2740039383/125000000000:ℝ)) (B:=(1248768359/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n25915 N d hb hSeed) (by norm_num)

private theorem n29165 : subboxRatio N d hb 8 ![14,14,16]≤(52190972483/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(518689875773/500000000000:ℝ)) (P:=(52190972483/50000000000:ℝ)) (Y:=(1248768359/1000000000000:ℝ)) (E:=(2740039383/125000000000:ℝ)) (C:=(192389649031/500000000000:ℝ)) (L:=(120125053/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n28915 N d hb hSeed) (n29164 N d hb hSeed) (n25915 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n29167 : subboxTail N d hb 8 ![14,14,16]≤(10960126199/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(52190972483/50000000000:ℝ)) (E:=(10960126199/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n29165 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n29287 : subboxTail N d hb 14 ![14,16,16]≤(331731957/200000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(25780414411/1000000000000:ℝ)) (B:=(331731957/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n26041 N d hb hSeed) (by norm_num)

private theorem n29288 : subboxRatio N d hb 8 ![14,16,16]≤(1051526389713/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(52190972483/50000000000:ℝ)) (P:=(1051526389713/1000000000000:ℝ)) (Y:=(331731957/200000000000:ℝ)) (E:=(25780414411/1000000000000:ℝ)) (C:=(200351444501/500000000000:ℝ)) (L:=(664629767/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n29165 N d hb hSeed) (n29287 N d hb hSeed) (n26041 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n29293 : subboxTail N d hb 8 ![14,16,16]≤(5156063543/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1051526389713/1000000000000:ℝ)) (E:=(5156063543/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n29288 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n29415 : subboxTail N d hb 14 ![16,16,16]≤(2217011539/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(7607395267/250000000000:ℝ)) (B:=(2217011539/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n26172 N d hb hSeed) (by norm_num)

private theorem n29416 : subboxRatio N d hb 8 ![16,16,16]≤(1060802555813/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1051526389713/1000000000000:ℝ)) (P:=(1060802555813/1000000000000:ℝ)) (Y:=(2217011539/1000000000000:ℝ)) (E:=(7607395267/250000000000:ℝ)) (C:=(208830533379/500000000000:ℝ)) (L:=(231489851/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n29288 N d hb hSeed) (n29415 N d hb hSeed) (n26172 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n29424 : subboxTail N d hb 8 ![16,16,16]≤(30429427973/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1060802555813/1000000000000:ℝ)) (E:=(30429427973/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n29416 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n29656 : subboxTail N d hb 8 ![8,10,10]≤(592960717/250000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(1143928027/50000000000:ℝ)) (B:=(592960717/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n26418 N d hb hSeed) (by norm_num)

private theorem n29657 : subboxRatio N d hb 5 ![8,10,10]≤(104573318301/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(129300342679/125000000000:ℝ)) (P:=(104573318301/100000000000:ℝ)) (Y:=(592960717/250000000000:ℝ)) (E:=(1143928027/50000000000:ℝ)) (C:=(110342160421/500000000000:ℝ)) (L:=(130857133/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n26306 N d hb hSeed) (n29656 N d hb hSeed) (n26418 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n29660 : subboxTail N d hb 5 ![8,10,10]≤(5719640133/250000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(104573318301/100000000000:ℝ)) (E:=(5719640133/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n29657 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n29834 : subboxTail N d hb 8 ![10,10,10]≤(381536709/100000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(30793581683/1000000000000:ℝ)) (B:=(381536709/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n26617 N d hb hSeed) (by norm_num)

private theorem n29835 : subboxRatio N d hb 5 ![10,10,10]≤(1061528818723/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(104573318301/100000000000:ℝ)) (P:=(1061528818723/1000000000000:ℝ)) (Y:=(381536709/100000000000:ℝ)) (E:=(30793581683/1000000000000:ℝ)) (C:=(248533011563/1000000000000:ℝ)) (L:=(948244673/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n29657 N d hb hSeed) (n29834 N d hb hSeed) (n26617 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n29839 : subboxTail N d hb 5 ![10,10,10]≤(30793581549/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1061528818723/1000000000000:ℝ)) (E:=(30793581549/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n29835 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n29840 : subboxTail N d hb 6 ![10,10,10]≤(3837887617/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(30793581549/1000000000000:ℝ)) (B:=(3837887617/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n29839 N d hb hSeed) (by norm_num)

private theorem n29841 : subboxRatio N d hb 6 ![10,10,10]≤(515469385519/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(3837887617/250000000000:ℝ)) (P:=(515469385519/500000000000:ℝ)) (n29840 N d hb hSeed) (by norm_num)

private theorem n30123 : subboxTail N d hb 10 ![10,10,12]≤(21694473/15625000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(19298228623/1000000000000:ℝ)) (B:=(21694473/15625000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n26925 N d hb hSeed) (by norm_num)

private theorem n30124 : subboxRatio N d hb 6 ![10,10,12]≤(64911380503/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(515469385519/500000000000:ℝ)) (P:=(64911380503/62500000000:ℝ)) (Y:=(21694473/15625000000:ℝ)) (E:=(19298228623/1000000000000:ℝ)) (C:=(268229052701/1000000000000:ℝ)) (L:=(93105407/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n29841 N d hb hSeed) (n30123 N d hb hSeed) (n26925 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n30126 : subboxTail N d hb 6 ![10,10,12]≤(9649114213/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(64911380503/62500000000:ℝ)) (E:=(9649114213/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n30124 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n30433 : subboxTail N d hb 10 ![10,12,12]≤(2027130553/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(24217484563/1000000000000:ℝ)) (B:=(2027130553/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n27257 N d hb hSeed) (by norm_num)

private theorem n30434 : subboxRatio N d hb 6 ![10,12,12]≤(262101644569/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(64911380503/62500000000:ℝ)) (P:=(262101644569/250000000000:ℝ)) (Y:=(2027130553/1000000000000:ℝ)) (E:=(24217484563/1000000000000:ℝ)) (C:=(144659296341/500000000000:ℝ)) (L:=(293243279/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n30124 N d hb hSeed) (n30433 N d hb hSeed) (n27257 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n30438 : subboxTail N d hb 6 ![10,12,12]≤(12108742021/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(262101644569/250000000000:ℝ)) (E:=(12108742021/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n30434 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n30856 : subboxTail N d hb 10 ![12,12,12]≤(1498253301/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(95679559/3125000000:ℝ)) (B:=(1498253301/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n27714 N d hb hSeed) (by norm_num)

private theorem n30857 : subboxRatio N d hb 6 ![12,12,12]≤(530588782551/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=9) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(262101644569/250000000000:ℝ)) (P:=(530588782551/500000000000:ℝ)) (Y:=(1498253301/500000000000:ℝ)) (E:=(2678697789/500000000000:ℝ)) (C:=(156420277617/500000000000:ℝ)) (L:=(937428789/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n30434 N d hb hSeed) (n30856 N d hb hSeed) (n27727 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n30863 : subboxTail N d hb 6 ![12,12,12]≤(15308728677/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(530588782551/500000000000:ℝ)) (E:=(15308728677/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n30857 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n30864 : subboxTail N d hb 7 ![12,12,12]≤(8562501217/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(15308728677/500000000000:ℝ)) (B:=(8562501217/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n30863 N d hb hSeed) (by norm_num)

private theorem n30865 : subboxRatio N d hb 7 ![12,12,12]≤(1034543270577/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(8562501217/500000000000:ℝ)) (P:=(1034543270577/1000000000000:ℝ)) (n30864 N d hb hSeed) (by norm_num)

private theorem n30870 : subboxTail N d hb 8 ![12,12,12]≤(4789191097/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(15308728677/500000000000:ℝ)) (B:=(4789191097/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n30863 N d hb hSeed) (by norm_num)

private theorem n30871 : subboxRatio N d hb 8 ![12,12,12]≤(509624254897/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(4789191097/500000000000:ℝ)) (P:=(509624254897/500000000000:ℝ)) (n30870 N d hb hSeed) (by norm_num)

private theorem n31239 : subboxTail N d hb 12 ![12,12,14]≤(1304239189/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11937264867/1000000000000:ℝ)) (B:=(1304239189/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n28132 N d hb hSeed) (by norm_num)

private theorem n31240 : subboxRatio N d hb 7 ![12,12,14]≤(208309931793/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1034543270577/1000000000000:ℝ)) (P:=(208309931793/200000000000:ℝ)) (Y:=(1304239189/1000000000000:ℝ)) (E:=(11937264867/1000000000000:ℝ)) (C:=(5164713483/15625000000:ℝ)) (L:=(43110539/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n30865 N d hb hSeed) (n31239 N d hb hSeed) (n28132 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n31246 : subboxTail N d hb 12 ![12,12,16]≤(81916413/50000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(13897412499/1000000000000:ℝ)) (B:=(81916413/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n28455 N d hb hSeed) (by norm_num)

private theorem n31247 : subboxRatio N d hb 8 ![12,12,14]≤(1023871123221/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(509624254897/500000000000:ℝ)) (P:=(1023871123221/1000000000000:ℝ)) (Y:=(81916413/50000000000:ℝ)) (E:=(13897412499/1000000000000:ℝ)) (C:=(171673590937/500000000000:ℝ)) (L:=(562515391/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n30871 N d hb hSeed) (n31246 N d hb hSeed) (n28455 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n31249 : subboxTail N d hb 8 ![12,12,14]≤(11937262407/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1023871123221/1000000000000:ℝ)) (E:=(11937262407/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n31247 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n31253 : subboxTail N d hb 10 ![12,12,14]≤(3945762363/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=10) (Y:=(11937262407/1000000000000:ℝ)) (B:=(3945762363/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n31249 N d hb hSeed) (by norm_num)

private theorem n31549 : subboxRatio N d hb 8 ![12,12,16]≤(1027789450809/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(509624254897/500000000000:ℝ)) (P:=(1027789450809/1000000000000:ℝ)) (Y:=(81916413/50000000000:ℝ)) (E:=(13897412499/1000000000000:ℝ)) (C:=(117887287301/1000000000000:ℝ)) (L:=(96569037/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n30871 N d hb hSeed) (n31246 N d hb hSeed) (n28455 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n31552 : subboxTail N d hb 8 ![12,12,16]≤(3474352251/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1027789450809/1000000000000:ℝ)) (E:=(3474352251/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n31549 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n31647 : subboxTail N d hb 12 ![12,14,14]≤(451679897/250000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(25110360009/1000000000000:ℝ)) (B:=(451679897/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n28560 N d hb hSeed) (by norm_num)

private theorem n31648 : subboxRatio N d hb 7 ![12,14,14]≤(1050189065647/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(208309931793/200000000000:ℝ)) (P:=(1050189065647/1000000000000:ℝ)) (Y:=(451679897/250000000000:ℝ)) (E:=(25110360009/1000000000000:ℝ)) (C:=(43623965231/125000000000:ℝ)) (L:=(630530179/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n31240 N d hb hSeed) (n31647 N d hb hSeed) (n28560 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n31653 : subboxTail N d hb 7 ![12,14,14]≤(25110355679/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(1050189065647/1000000000000:ℝ)) (E:=(25110355679/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n31648 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n31984 : subboxTail N d hb 12 ![14,14,14]≤(630007257/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(30489705789/1000000000000:ℝ)) (B:=(630007257/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n28913 N d hb hSeed) (by norm_num)

private theorem n31985 : subboxRatio N d hb 7 ![14,14,14]≤(530461379871/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1050189065647/1000000000000:ℝ)) (P:=(530461379871/500000000000:ℝ)) (Y:=(630007257/250000000000:ℝ)) (E:=(30489705789/1000000000000:ℝ)) (C:=(36889343289/100000000000:ℝ)) (L:=(929622159/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n31648 N d hb hSeed) (n31984 N d hb hSeed) (n28913 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n31993 : subboxTail N d hb 7 ![14,14,14]≤(3048969743/100000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(530461379871/500000000000:ℝ)) (E:=(3048969743/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n31985 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n31994 : subboxTail N d hb 8 ![14,14,14]≤(3703680843/200000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(3048969743/100000000000:ℝ)) (B:=(3703680843/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n31993 N d hb hSeed) (by norm_num)

private theorem n31995 : subboxRatio N d hb 8 ![14,14,14]≤(41495189589/40000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(3703680843/200000000000:ℝ)) (P:=(41495189589/40000000000:ℝ)) (n31994 N d hb hSeed) (by norm_num)

private theorem n32241 : subboxTail N d hb 14 ![14,14,16]≤(4877977/3906250000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(10960126199/500000000000:ℝ)) (B:=(4877977/3906250000:ℝ)) (by decide) (by norm_num) (by norm_num) (n29167 N d hb hSeed) (by norm_num)

private theorem n32242 : subboxRatio N d hb 8 ![14,14,16]≤(104381943149/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(41495189589/40000000000:ℝ)) (P:=(104381943149/100000000000:ℝ)) (Y:=(4877977/3906250000:ℝ)) (E:=(10960126199/500000000000:ℝ)) (C:=(96194755777/250000000000:ℝ)) (L:=(96099493/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n31995 N d hb hSeed) (n32241 N d hb hSeed) (n29167 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n32244 : subboxTail N d hb 8 ![14,14,16]≤(219202433/10000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(104381943149/100000000000:ℝ)) (E:=(219202433/10000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n32242 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n32362 : subboxTail N d hb 14 ![14,16,16]≤(1658648897/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(5156063543/200000000000:ℝ)) (B:=(1658648897/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n29293 N d hb hSeed) (by norm_num)

private theorem n32363 : subboxRatio N d hb 8 ![14,16,16]≤(105152636097/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(104381943149/100000000000:ℝ)) (P:=(105152636097/100000000000:ℝ)) (Y:=(1658648897/1000000000000:ℝ)) (E:=(5156063543/200000000000:ℝ)) (C:=(400702513197/1000000000000:ℝ)) (L:=(664624781/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n32242 N d hb hSeed) (n32362 N d hb hSeed) (n29293 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n32368 : subboxTail N d hb 8 ![14,16,16]≤(5156060663/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(105152636097/100000000000:ℝ)) (E:=(5156060663/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n32363 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n32490 : subboxTail N d hb 14 ![16,16,16]≤(2216992019/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(30429427973/1000000000000:ℝ)) (B:=(2216992019/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n29424 N d hb hSeed) (by norm_num)

private theorem n32491 : subboxRatio N d hb 8 ![16,16,16]≤(1060802508937/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(105152636097/100000000000:ℝ)) (P:=(1060802508937/1000000000000:ℝ)) (Y:=(2216992019/1000000000000:ℝ)) (E:=(30429427973/1000000000000:ℝ)) (C:=(104415135351/250000000000:ℝ)) (L:=(462975043/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n32363 N d hb hSeed) (n32490 N d hb hSeed) (n29424 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n32499 : subboxTail N d hb 8 ![16,16,16]≤(3042940447/100000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1060802508937/1000000000000:ℝ)) (E:=(3042940447/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n32491 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n32506 : subboxTail N d hb 11 ![16,16,16]≤(8213504469/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=11) (Y:=(3042940447/100000000000:ℝ)) (B:=(8213504469/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n32499 N d hb hSeed) (by norm_num)

private theorem n32724 : subboxTail N d hb 8 ![8,10,10]≤(2371842867/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(5719640133/250000000000:ℝ)) (B:=(2371842867/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n29660 N d hb hSeed) (by norm_num)

private theorem n32725 : subboxRatio N d hb 5 ![8,10,10]≤(32679161969/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(129300342679/125000000000:ℝ)) (P:=(32679161969/31250000000:ℝ)) (Y:=(2371842867/1000000000000:ℝ)) (E:=(5719640133/250000000000:ℝ)) (C:=(3448192513/15625000000:ℝ)) (L:=(130857133/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n26306 N d hb hSeed) (n32724 N d hb hSeed) (n29660 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n32889 : subboxTail N d hb 8 ![10,10,10]≤(3815367063/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(30793581549/1000000000000:ℝ)) (B:=(3815367063/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n29839 N d hb hSeed) (by norm_num)

private theorem n32890 : subboxRatio N d hb 5 ![10,10,10]≤(530764409347/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(32679161969/31250000000:ℝ)) (P:=(530764409347/500000000000:ℝ)) (Y:=(3815367063/1000000000000:ℝ)) (E:=(30793581549/1000000000000:ℝ)) (C:=(31066626389/125000000000:ℝ)) (L:=(118530583/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n32725 N d hb hSeed) (n32889 N d hb hSeed) (n29839 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n32894 : subboxTail N d hb 5 ![10,10,10]≤(15396790767/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(530764409347/500000000000:ℝ)) (E:=(15396790767/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n32890 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n32895 : subboxTail N d hb 6 ![10,10,10]≤(15351550459/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(15396790767/500000000000:ℝ)) (B:=(15351550459/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n32894 N d hb hSeed) (by norm_num)

private theorem n32896 : subboxRatio N d hb 6 ![10,10,10]≤(51546938551/50000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(15351550459/1000000000000:ℝ)) (P:=(51546938551/50000000000:ℝ)) (n32895 N d hb hSeed) (by norm_num)

private theorem n33153 : subboxTail N d hb 10 ![10,10,12]≤(173555781/125000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(9649114213/500000000000:ℝ)) (B:=(173555781/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n30126 N d hb hSeed) (by norm_num)

private theorem n33154 : subboxRatio N d hb 6 ![10,10,12]≤(207716417601/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(51546938551/50000000000:ℝ)) (P:=(207716417601/200000000000:ℝ)) (Y:=(173555781/125000000000:ℝ)) (E:=(9649114213/500000000000:ℝ)) (C:=(33528631469/125000000000:ℝ)) (L:=(18621081/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n32896 N d hb hSeed) (n33153 N d hb hSeed) (n30126 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n33156 : subboxTail N d hb 6 ![10,10,12]≤(3859645681/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(207716417601/200000000000:ℝ)) (E:=(3859645681/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n33154 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n33165 : subboxTail N d hb 9 ![10,10,12]≤(1340436261/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=9) (Y:=(3859645681/200000000000:ℝ)) (B:=(1340436261/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n33156 N d hb hSeed) (by norm_num)

private theorem n33433 : subboxTail N d hb 10 ![10,12,12]≤(25339131/12500000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(12108742021/500000000000:ℝ)) (B:=(25339131/12500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n30438 N d hb hSeed) (by norm_num)

private theorem n33434 : subboxRatio N d hb 6 ![10,12,12]≤(524203289079/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(207716417601/200000000000:ℝ)) (P:=(524203289079/500000000000:ℝ)) (Y:=(25339131/12500000000:ℝ)) (E:=(12108742021/500000000000:ℝ)) (C:=(36164823823/125000000000:ℝ)) (L:=(586486533/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n33154 N d hb hSeed) (n33433 N d hb hSeed) (n30438 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n33438 : subboxTail N d hb 6 ![10,12,12]≤(24217483983/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(524203289079/500000000000:ℝ)) (E:=(24217483983/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n33434 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n33819 : subboxTail N d hb 10 ![12,12,12]≤(2996506353/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(15308728677/500000000000:ℝ)) (B:=(2996506353/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n30863 N d hb hSeed) (by norm_num)

private theorem n33820 : subboxRatio N d hb 6 ![12,12,12]≤(530588782371/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(524203289079/500000000000:ℝ)) (P:=(530588782371/500000000000:ℝ)) (Y:=(2996506353/1000000000000:ℝ)) (E:=(15308728677/500000000000:ℝ)) (C:=(39105068737/125000000000:ℝ)) (L:=(187485739/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n33434 N d hb hSeed) (n33819 N d hb hSeed) (n30863 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n33826 : subboxTail N d hb 6 ![12,12,12]≤(30617457173/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(530588782371/500000000000:ℝ)) (E:=(30617457173/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n33820 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n33827 : subboxTail N d hb 7 ![12,12,12]≤(3425000463/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(30617457173/1000000000000:ℝ)) (B:=(3425000463/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n33826 N d hb hSeed) (by norm_num)

private theorem n33828 : subboxRatio N d hb 7 ![12,12,12]≤(206908654067/200000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(3425000463/200000000000:ℝ)) (P:=(206908654067/200000000000:ℝ)) (n33827 N d hb hSeed) (by norm_num)

private theorem n33833 : subboxTail N d hb 8 ![12,12,12]≤(9578382119/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(30617457173/1000000000000:ℝ)) (B:=(9578382119/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n33826 N d hb hSeed) (by norm_num)

private theorem n33834 : subboxRatio N d hb 8 ![12,12,12]≤(1019248509643/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(9578382119/1000000000000:ℝ)) (P:=(1019248509643/1000000000000:ℝ)) (n33833 N d hb hSeed) (by norm_num)

private theorem n33839 : subboxTail N d hb 9 ![12,12,12]≤(535739513/100000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=9) (Y:=(30617457173/1000000000000:ℝ)) (B:=(535739513/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n33826 N d hb hSeed) (by norm_num)

private theorem n34177 : subboxTail N d hb 12 ![12,12,14]≤(652119393/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11937262407/1000000000000:ℝ)) (B:=(652119393/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n31249 N d hb hSeed) (by norm_num)

private theorem n34178 : subboxRatio N d hb 7 ![12,12,14]≤(1041549658353/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=10) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(206908654067/200000000000:ℝ)) (P:=(1041549658353/1000000000000:ℝ)) (Y:=(652119393/500000000000:ℝ)) (E:=(3945762363/1000000000000:ℝ)) (C:=(2582356609/7812500000:ℝ)) (L:=(86221047/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n33828 N d hb hSeed) (n34177 N d hb hSeed) (n31253 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n34184 : subboxTail N d hb 12 ![12,12,16]≤(819163821/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(3474352251/250000000000:ℝ)) (B:=(819163821/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n31552 N d hb hSeed) (by norm_num)

private theorem n34185 : subboxRatio N d hb 8 ![12,12,14]≤(1023871122561/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1019248509643/1000000000000:ℝ)) (P:=(1023871122561/1000000000000:ℝ)) (Y:=(819163821/500000000000:ℝ)) (E:=(3474352251/250000000000:ℝ)) (C:=(34334716029/100000000000:ℝ)) (L:=(562515143/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n33834 N d hb hSeed) (n34184 N d hb hSeed) (n31552 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n34187 : subboxTail N d hb 8 ![12,12,14]≤(11937262077/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1023871122561/1000000000000:ℝ)) (E:=(11937262077/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n34185 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n34465 : subboxRatio N d hb 8 ![12,12,16]≤(51389472493/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1019248509643/1000000000000:ℝ)) (P:=(51389472493/50000000000:ℝ)) (Y:=(819163821/500000000000:ℝ)) (E:=(3474352251/250000000000:ℝ)) (C:=(117887272479/1000000000000:ℝ)) (L:=(193137977/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n33834 N d hb hSeed) (n34184 N d hb hSeed) (n31552 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n34468 : subboxTail N d hb 8 ![12,12,16]≤(13897408529/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(51389472493/50000000000:ℝ)) (E:=(13897408529/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n34465 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n34556 : subboxTail N d hb 12 ![12,14,14]≤(903359527/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(25110355679/1000000000000:ℝ)) (B:=(903359527/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n31653 N d hb hSeed) (by norm_num)

private theorem n34557 : subboxRatio N d hb 7 ![12,14,14]≤(525094532251/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1041549658353/1000000000000:ℝ)) (P:=(525094532251/500000000000:ℝ)) (Y:=(903359527/500000000000:ℝ)) (E:=(25110355679/1000000000000:ℝ)) (C:=(17449585233/50000000000:ℝ)) (L:=(315264981/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n34178 N d hb hSeed) (n34556 N d hb hSeed) (n31653 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n34562 : subboxTail N d hb 7 ![12,14,14]≤(5022071021/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(525094532251/500000000000:ℝ)) (E:=(5022071021/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n34557 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n34871 : subboxTail N d hb 12 ![14,14,14]≤(630006961/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(3048969743/100000000000:ℝ)) (B:=(630006961/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n31993 N d hb hSeed) (by norm_num)

private theorem n34872 : subboxRatio N d hb 7 ![14,14,14]≤(33153836171/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(525094532251/500000000000:ℝ)) (P:=(33153836171/31250000000:ℝ)) (Y:=(630006961/250000000000:ℝ)) (E:=(3048969743/100000000000:ℝ)) (C:=(368893404017/1000000000000:ℝ)) (L:=(929621649/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n34557 N d hb hSeed) (n34871 N d hb hSeed) (n31993 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n34880 : subboxTail N d hb 7 ![14,14,14]≤(7622424073/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(33153836171/31250000000:ℝ)) (E:=(7622424073/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n34872 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n34881 : subboxTail N d hb 8 ![14,14,14]≤(740736137/40000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(7622424073/250000000000:ℝ)) (B:=(740736137/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n34880 N d hb hSeed) (by norm_num)

private theorem n34882 : subboxRatio N d hb 8 ![14,14,14]≤(259344934529/250000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(740736137/40000000000:ℝ)) (P:=(259344934529/250000000000:ℝ)) (n34881 N d hb hSeed) (by norm_num)

private theorem n35115 : subboxTail N d hb 14 ![14,14,16]≤(249752241/200000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(219202433/10000000000:ℝ)) (B:=(249752241/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n32244 N d hb hSeed) (by norm_num)

private theorem n35116 : subboxRatio N d hb 8 ![14,14,16]≤(41752777159/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(259344934529/250000000000:ℝ)) (P:=(41752777159/40000000000:ℝ)) (Y:=(249752241/200000000000:ℝ)) (E:=(219202433/10000000000:ℝ)) (C:=(76955796637/200000000000:ℝ)) (L:=(240248533/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n34882 N d hb hSeed) (n35115 N d hb hSeed) (n32244 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n35118 : subboxTail N d hb 8 ![14,14,16]≤(548006051/25000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(41752777159/40000000000:ℝ)) (E:=(548006051/25000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n35116 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n35229 : subboxTail N d hb 14 ![14,16,16]≤(414661819/250000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(5156060663/200000000000:ℝ)) (B:=(414661819/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n32368 N d hb hSeed) (by norm_num)

private theorem n35230 : subboxRatio N d hb 8 ![14,16,16]≤(1051526356909/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(41752777159/40000000000:ℝ)) (P:=(1051526356909/1000000000000:ℝ)) (Y:=(414661819/250000000000:ℝ)) (E:=(5156060663/200000000000:ℝ)) (C:=(400702457267/1000000000000:ℝ)) (L:=(664624039/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n35116 N d hb hSeed) (n35229 N d hb hSeed) (n32368 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n35235 : subboxTail N d hb 8 ![14,16,16]≤(161126883/6250000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1051526356909/1000000000000:ℝ)) (E:=(161126883/6250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n35230 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n35353 : subboxTail N d hb 14 ![16,16,16]≤(2216989023/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(3042940447/100000000000:ℝ)) (B:=(2216989023/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n32499 N d hb hSeed) (by norm_num)

private theorem n35354 : subboxRatio N d hb 8 ![16,16,16]≤(212160500429/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1051526356909/1000000000000:ℝ)) (P:=(212160500429/200000000000:ℝ)) (Y:=(2216989023/1000000000000:ℝ)) (E:=(8213504469/1000000000000:ℝ)) (C:=(83532092169/200000000000:ℝ)) (L:=(925948657/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n35230 N d hb hSeed) (n35353 N d hb hSeed) (n32506 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n35362 : subboxTail N d hb 8 ![16,16,16]≤(3803675133/125000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(212160500429/200000000000:ℝ)) (E:=(3803675133/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n35354 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n35970 : subboxTail N d hb 10 ![10,10,12]≤(694223123/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(3859645681/200000000000:ℝ)) (B:=(694223123/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n33156 N d hb hSeed) (by norm_num)

private theorem n35971 : subboxRatio N d hb 6 ![10,10,12]≤(519291044001/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=9) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(51546938551/50000000000:ℝ)) (P:=(519291044001/500000000000:ℝ)) (Y:=(694223123/500000000000:ℝ)) (E:=(1340436261/500000000000:ℝ)) (C:=(6705726297/25000000000:ℝ)) (L:=(18621081/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n32896 N d hb hSeed) (n35970 N d hb hSeed) (n33165 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n36221 : subboxTail N d hb 10 ![10,12,12]≤(253391309/125000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(24217483983/1000000000000:ℝ)) (B:=(253391309/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n33438 N d hb hSeed) (by norm_num)

private theorem n36222 : subboxRatio N d hb 6 ![10,12,12]≤(262101644537/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(519291044001/500000000000:ℝ)) (P:=(262101644537/250000000000:ℝ)) (Y:=(253391309/125000000000:ℝ)) (E:=(24217483983/1000000000000:ℝ)) (C:=(144659295183/500000000000:ℝ)) (L:=(58648653/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n35971 N d hb hSeed) (n36221 N d hb hSeed) (n33438 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n36226 : subboxTail N d hb 6 ![10,12,12]≤(12108741989/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(262101644537/250000000000:ℝ)) (E:=(12108741989/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n36222 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n36569 : subboxTail N d hb 10 ![12,12,12]≤(2996506323/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(30617457173/1000000000000:ℝ)) (B:=(2996506323/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n33826 N d hb hSeed) (by norm_num)

private theorem n36570 : subboxRatio N d hb 6 ![12,12,12]≤(33161798897/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=9) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(262101644537/250000000000:ℝ)) (P:=(33161798897/31250000000:ℝ)) (Y:=(2996506323/1000000000000:ℝ)) (E:=(535739513/100000000000:ℝ)) (C:=(312840549299/1000000000000:ℝ)) (L:=(234357171/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n36222 N d hb hSeed) (n36569 N d hb hSeed) (n33839 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n36576 : subboxTail N d hb 6 ![12,12,12]≤(15308728577/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(33161798897/31250000000:ℝ)) (E:=(15308728577/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n36570 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n36577 : subboxTail N d hb 7 ![12,12,12]≤(17125002303/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(15308728577/500000000000:ℝ)) (B:=(17125002303/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n36576 N d hb hSeed) (by norm_num)

private theorem n36578 : subboxRatio N d hb 7 ![12,12,12]≤(103454327031/100000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(17125002303/1000000000000:ℝ)) (P:=(103454327031/100000000000:ℝ)) (n36577 N d hb hSeed) (by norm_num)

private theorem n36583 : subboxTail N d hb 8 ![12,12,12]≤(9578382111/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(15308728577/500000000000:ℝ)) (B:=(9578382111/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n36576 N d hb hSeed) (by norm_num)

private theorem n36584 : subboxRatio N d hb 8 ![12,12,12]≤(509624254813/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(9578382111/1000000000000:ℝ)) (P:=(509624254813/500000000000:ℝ)) (n36583 N d hb hSeed) (by norm_num)

private theorem n36895 : subboxTail N d hb 12 ![12,12,14]≤(326059683/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11937262077/1000000000000:ℝ)) (B:=(326059683/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n34187 N d hb hSeed) (by norm_num)

private theorem n36896 : subboxRatio N d hb 7 ![12,12,14]≤(26038741457/25000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(103454327031/100000000000:ℝ)) (P:=(26038741457/25000000000:ℝ)) (Y:=(326059683/250000000000:ℝ)) (E:=(11937262077/1000000000000:ℝ)) (C:=(330541643629/1000000000000:ℝ)) (L:=(215552607/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n36578 N d hb hSeed) (n36895 N d hb hSeed) (n34187 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n36902 : subboxTail N d hb 12 ![12,12,16]≤(819163779/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(13897408529/1000000000000:ℝ)) (B:=(819163779/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n34468 N d hb hSeed) (by norm_num)

private theorem n36903 : subboxRatio N d hb 8 ![12,12,14]≤(255967780619/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(509624254813/500000000000:ℝ)) (P:=(255967780619/250000000000:ℝ)) (Y:=(819163779/500000000000:ℝ)) (E:=(13897408529/1000000000000:ℝ)) (C:=(68669431471/200000000000:ℝ)) (L:=(562515109/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n36584 N d hb hSeed) (n36902 N d hb hSeed) (n34468 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n36905 : subboxTail N d hb 8 ![12,12,14]≤(2387452407/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(255967780619/250000000000:ℝ)) (E:=(2387452407/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n36903 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n37157 : subboxRatio N d hb 8 ![12,12,16]≤(1027789449737/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(509624254813/500000000000:ℝ)) (P:=(1027789449737/1000000000000:ℝ)) (Y:=(819163779/500000000000:ℝ)) (E:=(13897408529/1000000000000:ℝ)) (C:=(1841988601/15625000000:ℝ)) (L:=(193137963/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n36584 N d hb hSeed) (n36902 N d hb hSeed) (n34468 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n37160 : subboxTail N d hb 8 ![12,12,16]≤(3474352117/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1027789449737/1000000000000:ℝ)) (E:=(3474352117/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n37157 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n37244 : subboxTail N d hb 12 ![12,14,14]≤(1806718983/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(5022071021/200000000000:ℝ)) (B:=(1806718983/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n34562 N d hb hSeed) (by norm_num)

private theorem n37245 : subboxRatio N d hb 7 ![12,14,14]≤(26254726609/25000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(26038741457/25000000000:ℝ)) (P:=(26254726609/25000000000:ℝ)) (Y:=(1806718983/1000000000000:ℝ)) (E:=(5022071021/200000000000:ℝ)) (C:=(174495851183/500000000000:ℝ)) (L:=(630529933/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n36896 N d hb hSeed) (n37244 N d hb hSeed) (n34562 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n37250 : subboxTail N d hb 7 ![12,14,14]≤(12555177517/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(26254726609/25000000000:ℝ)) (E:=(12555177517/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n37245 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n37540 : subboxTail N d hb 12 ![14,14,14]≤(2520027683/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(7622424073/250000000000:ℝ)) (B:=(2520027683/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n34880 N d hb hSeed) (by norm_num)

private theorem n37541 : subboxRatio N d hb 7 ![14,14,14]≤(1060922757179/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(26254726609/25000000000:ℝ)) (P:=(1060922757179/1000000000000:ℝ)) (Y:=(2520027683/1000000000000:ℝ)) (E:=(7622424073/250000000000:ℝ)) (C:=(368893400097/1000000000000:ℝ)) (L:=(46481079/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n37245 N d hb hSeed) (n37540 N d hb hSeed) (n34880 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n37549 : subboxTail N d hb 7 ![14,14,14]≤(6097939229/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1060922757179/1000000000000:ℝ)) (E:=(6097939229/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n37541 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n37550 : subboxTail N d hb 8 ![14,14,14]≤(18518403323/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(6097939229/200000000000:ℝ)) (B:=(18518403323/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n37549 N d hb hSeed) (by norm_num)

private theorem n37551 : subboxRatio N d hb 8 ![14,14,14]≤(259344934477/250000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(18518403323/1000000000000:ℝ)) (P:=(259344934477/250000000000:ℝ)) (n37550 N d hb hSeed) (by norm_num)

private theorem n37770 : subboxTail N d hb 14 ![14,14,16]≤(1248761079/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(548006051/25000000000:ℝ)) (B:=(1248761079/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n35118 N d hb hSeed) (by norm_num)

private theorem n37771 : subboxRatio N d hb 8 ![14,14,16]≤(1043819428643/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(259344934477/250000000000:ℝ)) (P:=(1043819428643/1000000000000:ℝ)) (Y:=(1248761079/1000000000000:ℝ)) (E:=(548006051/25000000000:ℝ)) (C:=(24048686101/62500000000:ℝ)) (L:=(480497011/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n37551 N d hb hSeed) (n37770 N d hb hSeed) (n35118 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n37773 : subboxTail N d hb 8 ![14,14,16]≤(10960120937/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1043819428643/1000000000000:ℝ)) (E:=(10960120937/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n37771 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n37875 : subboxTail N d hb 14 ![14,16,16]≤(1658647047/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(161126883/6250000000:ℝ)) (B:=(1658647047/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n35235 N d hb hSeed) (by norm_num)

private theorem n37876 : subboxRatio N d hb 8 ![14,16,16]≤(1051526356363/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1043819428643/1000000000000:ℝ)) (P:=(1051526356363/1000000000000:ℝ)) (Y:=(1658647047/1000000000000:ℝ)) (E:=(161126883/6250000000:ℝ)) (C:=(40070244937/100000000000:ℝ)) (L:=(332311967/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n37771 N d hb hSeed) (n37875 N d hb hSeed) (n35235 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n37881 : subboxTail N d hb 8 ![14,16,16]≤(12890150503/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1051526356363/1000000000000:ℝ)) (E:=(12890150503/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n37876 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n37993 : subboxTail N d hb 14 ![16,16,16]≤(554247147/250000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(3803675133/125000000000:ℝ)) (B:=(554247147/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n35362 N d hb hSeed) (by norm_num)

private theorem n37994 : subboxRatio N d hb 8 ![16,16,16]≤(106080250121/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1051526356363/1000000000000:ℝ)) (P:=(106080250121/100000000000:ℝ)) (Y:=(554247147/250000000000:ℝ)) (E:=(3803675133/125000000000:ℝ)) (C:=(208830224531/500000000000:ℝ)) (L:=(925948449/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n37876 N d hb hSeed) (n37993 N d hb hSeed) (n35362 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n38002 : subboxTail N d hb 8 ![16,16,16]≤(6085880119/200000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(106080250121/100000000000:ℝ)) (E:=(6085880119/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n37994 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n38823 : subboxTail N d hb 10 ![10,12,12]≤(2027130471/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(12108741989/500000000000:ℝ)) (B:=(2027130471/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n36226 N d hb hSeed) (by norm_num)

private theorem n38824 : subboxRatio N d hb 6 ![10,12,12]≤(524203289073/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(519291044001/500000000000:ℝ)) (P:=(524203289073/500000000000:ℝ)) (Y:=(2027130471/1000000000000:ℝ)) (E:=(12108741989/500000000000:ℝ)) (C:=(72329647581/250000000000:ℝ)) (L:=(58648653/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n35971 N d hb hSeed) (n38823 N d hb hSeed) (n36226 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n39130 : subboxTail N d hb 10 ![12,12,12]≤(37456329/12500000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(15308728577/500000000000:ℝ)) (B:=(37456329/12500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n36576 N d hb hSeed) (by norm_num)

private theorem n39131 : subboxRatio N d hb 6 ![12,12,12]≤(1061177564699/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(524203289073/500000000000:ℝ)) (P:=(1061177564699/1000000000000:ℝ)) (Y:=(37456329/12500000000:ℝ)) (E:=(15308728577/500000000000:ℝ)) (C:=(62568109839/200000000000:ℝ)) (L:=(468714341/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n38824 N d hb hSeed) (n39130 N d hb hSeed) (n36576 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n39137 : subboxTail N d hb 6 ![12,12,12]≤(59799721/1953125000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1061177564699/1000000000000:ℝ)) (E:=(59799721/1953125000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n39131 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n39138 : subboxTail N d hb 7 ![12,12,12]≤(8562501151/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(59799721/1953125000:ℝ)) (B:=(8562501151/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n39137 N d hb hSeed) (by norm_num)

private theorem n39139 : subboxRatio N d hb 7 ![12,12,12]≤(258635817577/250000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(8562501151/500000000000:ℝ)) (P:=(258635817577/250000000000:ℝ)) (n39138 N d hb hSeed) (by norm_num)

private theorem n39144 : subboxTail N d hb 8 ![12,12,12]≤(957838211/100000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(59799721/1953125000:ℝ)) (B:=(957838211/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n39137 N d hb hSeed) (by norm_num)

private theorem n39145 : subboxRatio N d hb 8 ![12,12,12]≤(127406063703/125000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(957838211/100000000000:ℝ)) (P:=(127406063703/125000000000:ℝ)) (n39144 N d hb hSeed) (by norm_num)

private theorem n39417 : subboxTail N d hb 12 ![12,12,14]≤(52169549/40000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(2387452407/200000000000:ℝ)) (B:=(52169549/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n36905 N d hb hSeed) (by norm_num)

private theorem n39418 : subboxRatio N d hb 7 ![12,12,14]≤(32548426821/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(258635817577/250000000000:ℝ)) (P:=(32548426821/31250000000:ℝ)) (Y:=(52169549/40000000000:ℝ)) (E:=(2387452407/200000000000:ℝ)) (C:=(82635410831/250000000000:ℝ)) (L:=(431105211/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n39139 N d hb hSeed) (n39417 N d hb hSeed) (n36905 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n39424 : subboxTail N d hb 12 ![12,12,16]≤(1638327547/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(3474352117/250000000000:ℝ)) (B:=(1638327547/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n37160 N d hb hSeed) (by norm_num)

private theorem n39425 : subboxRatio N d hb 8 ![12,12,14]≤(31995972577/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(127406063703/125000000000:ℝ)) (P:=(31995972577/31250000000:ℝ)) (Y:=(1638327547/1000000000000:ℝ)) (E:=(3474352117/250000000000:ℝ)) (C:=(85836789239/250000000000:ℝ)) (L:=(112503021/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n39145 N d hb hSeed) (n39424 N d hb hSeed) (n37160 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n39427 : subboxTail N d hb 8 ![12,12,14]≤(11937262029/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(31995972577/31250000000:ℝ)) (E:=(11937262029/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n39425 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n39730 : subboxTail N d hb 12 ![12,14,14]≤(72268759/40000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(12555177517/500000000000:ℝ)) (B:=(72268759/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n37250 N d hb hSeed) (by norm_num)

private theorem n39731 : subboxRatio N d hb 7 ![12,14,14]≤(131273633043/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(32548426821/31250000000:ℝ)) (P:=(131273633043/125000000000:ℝ)) (Y:=(72268759/40000000000:ℝ)) (E:=(12555177517/500000000000:ℝ)) (C:=(174495851071/500000000000:ℝ)) (L:=(63052993/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n39418 N d hb hSeed) (n39730 N d hb hSeed) (n37250 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n39736 : subboxTail N d hb 7 ![12,14,14]≤(12555177513/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(131273633043/125000000000:ℝ)) (E:=(12555177513/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n39731 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n39745 : subboxTail N d hb 9 ![12,14,14]≤(438165277/50000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=9) (Y:=(12555177513/500000000000:ℝ)) (B:=(438165277/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n39736 N d hb hSeed) (by norm_num)

private theorem n39999 : subboxTail N d hb 12 ![14,14,14]≤(1260013831/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(6097939229/200000000000:ℝ)) (B:=(1260013831/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n37549 N d hb hSeed) (by norm_num)

private theorem n40000 : subboxRatio N d hb 7 ![14,14,14]≤(1060922757143/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(131273633043/125000000000:ℝ)) (P:=(1060922757143/1000000000000:ℝ)) (Y:=(1260013831/500000000000:ℝ)) (E:=(6097939229/200000000000:ℝ)) (C:=(368893399579/1000000000000:ℝ)) (L:=(929621571/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n39731 N d hb hSeed) (n39999 N d hb hSeed) (n37549 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n40008 : subboxTail N d hb 7 ![14,14,14]≤(30489696127/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(1060922757143/1000000000000:ℝ)) (E:=(30489696127/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n40000 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n40009 : subboxTail N d hb 8 ![14,14,14]≤(18518403311/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(30489696127/1000000000000:ℝ)) (B:=(18518403311/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n40008 N d hb hSeed) (by norm_num)

private theorem n40010 : subboxRatio N d hb 8 ![14,14,14]≤(259344934471/250000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(18518403311/1000000000000:ℝ)) (P:=(259344934471/250000000000:ℝ)) (n40009 N d hb hSeed) (by norm_num)

private theorem n40027 : subboxTail N d hb 12 ![14,14,14]≤(2520027659/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(30489696127/1000000000000:ℝ)) (B:=(2520027659/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n40008 N d hb hSeed) (by norm_num)

private theorem n40211 : subboxTail N d hb 14 ![14,14,16]≤(1248761063/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(10960120937/500000000000:ℝ)) (B:=(1248761063/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n37773 N d hb hSeed) (by norm_num)

private theorem n40212 : subboxRatio N d hb 8 ![14,14,16]≤(260954857151/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(259344934471/250000000000:ℝ)) (P:=(260954857151/250000000000:ℝ)) (Y:=(1248761063/1000000000000:ℝ)) (E:=(10960120937/500000000000:ℝ)) (C:=(24048686059/62500000000:ℝ)) (L:=(120124251/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n40010 N d hb hSeed) (n40211 N d hb hSeed) (n37773 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n40214 : subboxTail N d hb 8 ![14,14,16]≤(4384048371/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(260954857151/250000000000:ℝ)) (E:=(4384048371/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n40212 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n40308 : subboxTail N d hb 14 ![14,16,16]≤(207330877/125000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(12890150503/500000000000:ℝ)) (B:=(207330877/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n37881 N d hb hSeed) (by norm_num)

private theorem n40309 : subboxRatio N d hb 8 ![14,16,16]≤(210305271259/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(260954857151/250000000000:ℝ)) (P:=(210305271259/200000000000:ℝ)) (Y:=(207330877/125000000000:ℝ)) (E:=(12890150503/500000000000:ℝ)) (C:=(400702448293/1000000000000:ℝ)) (L:=(8307799/12500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n40212 N d hb hSeed) (n40308 N d hb hSeed) (n37881 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n40314 : subboxTail N d hb 8 ![14,16,16]≤(6445075243/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(210305271259/200000000000:ℝ)) (E:=(6445075243/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n40309 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n40330 : subboxTail N d hb 14 ![14,16,16]≤(414661753/250000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(6445075243/250000000000:ℝ)) (B:=(414661753/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n40314 N d hb hSeed) (by norm_num)

private theorem n40417 : subboxTail N d hb 14 ![16,16,16]≤(138561783/62500000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(6085880119/200000000000:ℝ)) (B:=(138561783/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n38002 N d hb hSeed) (by norm_num)

private theorem n40418 : subboxRatio N d hb 8 ![16,16,16]≤(106080250109/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(210305271259/200000000000:ℝ)) (P:=(106080250109/100000000000:ℝ)) (Y:=(138561783/62500000000:ℝ)) (E:=(6085880119/200000000000:ℝ)) (C:=(5220755593/12500000000:ℝ)) (L:=(46297421/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n40309 N d hb hSeed) (n40417 N d hb hSeed) (n38002 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n40426 : subboxTail N d hb 8 ![16,16,16]≤(6085880107/200000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(106080250109/100000000000:ℝ)) (E:=(6085880107/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n40418 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n41775 : subboxTail N d hb 12 ![12,12,14]≤(326059681/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(11937262029/1000000000000:ℝ)) (B:=(326059681/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n39427 N d hb hSeed) (by norm_num)

private theorem n41776 : subboxRatio N d hb 7 ![12,12,14]≤(1041549658271/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(258635817577/250000000000:ℝ)) (P:=(1041549658271/1000000000000:ℝ)) (Y:=(326059681/250000000000:ℝ)) (E:=(11937262029/1000000000000:ℝ)) (C:=(4131770541/12500000000:ℝ)) (L:=(431105211/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n39139 N d hb hSeed) (n41775 N d hb hSeed) (n39427 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n42054 : subboxTail N d hb 12 ![12,14,14]≤(903359487/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(12555177513/500000000000:ℝ)) (B:=(903359487/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n39736 N d hb hSeed) (by norm_num)

private theorem n42055 : subboxRatio N d hb 7 ![12,14,14]≤(1050189064341/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=9) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1041549658271/1000000000000:ℝ)) (P:=(1050189064341/1000000000000:ℝ)) (Y:=(903359487/500000000000:ℝ)) (E:=(438165277/50000000000:ℝ)) (C:=(174495851069/500000000000:ℝ)) (L:=(63052993/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n41776 N d hb hSeed) (n42054 N d hb hSeed) (n39745 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n42290 : subboxRatio N d hb 7 ![14,14,14]≤(530461378569/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1050189064341/1000000000000:ℝ)) (P:=(530461378569/500000000000:ℝ)) (Y:=(2520027659/1000000000000:ℝ)) (E:=(30489696127/1000000000000:ℝ)) (C:=(36889339949/100000000000:ℝ)) (L:=(929621569/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n42055 N d hb hSeed) (n40027 N d hb hSeed) (n40008 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n42298 : subboxTail N d hb 7 ![14,14,14]≤(7622424031/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(530461378569/500000000000:ℝ)) (E:=(7622424031/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n42290 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n42299 : subboxTail N d hb 8 ![14,14,14]≤(18518403309/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=8) (Y:=(7622424031/250000000000:ℝ)) (B:=(18518403309/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n42298 N d hb hSeed) (by norm_num)

private theorem n42300 : subboxRatio N d hb 8 ![14,14,14]≤(25934493447/25000000000:ℝ) :=
  ratio_from_tail N d hb ![14,14,14] (t:=8) (Y:=(18518403309/1000000000000:ℝ)) (P:=(25934493447/25000000000:ℝ)) (n42299 N d hb hSeed) (by norm_num)

private theorem n42469 : subboxRatio N d hb 7 ![14,14,16]≤(5353467397/5000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1050189064341/1000000000000:ℝ)) (P:=(5353467397/5000000000:ℝ)) (Y:=(2520027659/1000000000000:ℝ)) (E:=(7622424031/250000000000:ℝ)) (C:=(68041170099/500000000000:ℝ)) (L:=(342931261/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n42055 N d hb hSeed) (n40027 N d hb hSeed) (n42298 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n42479 : subboxTail N d hb 14 ![14,14,16]≤(1248761061/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(4384048371/200000000000:ℝ)) (B:=(1248761061/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n40214 N d hb hSeed) (by norm_num)

private theorem n42480 : subboxRatio N d hb 8 ![14,14,16]≤(521909714299/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(25934493447/25000000000:ℝ)) (P:=(521909714299/500000000000:ℝ)) (Y:=(1248761061/1000000000000:ℝ)) (E:=(4384048371/200000000000:ℝ)) (C:=(7695579537/20000000000:ℝ)) (L:=(480497003/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n42300 N d hb hSeed) (n42479 N d hb hSeed) (n40214 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n42482 : subboxTail N d hb 8 ![14,14,16]≤(5480060463/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(521909714299/500000000000:ℝ)) (E:=(5480060463/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n42480 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n42556 : subboxTail N d hb 14 ![14,14,16]≤(62438053/50000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(5480060463/250000000000:ℝ)) (B:=(62438053/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n42482 N d hb hSeed) (by norm_num)

private theorem n42557 : subboxRatio N d hb 7 ![14,16,16]≤(1082215698553/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![7,14,16]) (c₂:=![14,14,16])
    (A:=(5353467397/5000000000:ℝ)) (P:=(1082215698553/1000000000000:ℝ)) (Y:=(62438053/50000000000:ℝ)) (E:=(5480060463/250000000000:ℝ)) (C:=(76955795353/200000000000:ℝ)) (L:=(240248501/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n42469 N d hb hSeed) (n42556 N d hb hSeed) (n42482 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n42568 : subboxRatio N d hb 8 ![14,16,16]≤(525763178143/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(521909714299/500000000000:ℝ)) (P:=(525763178143/500000000000:ℝ)) (Y:=(414661753/250000000000:ℝ)) (E:=(6445075243/250000000000:ℝ)) (C:=(400702448147/1000000000000:ℝ)) (L:=(332311959/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n42480 N d hb hSeed) (n40330 N d hb hSeed) (n40314 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n42573 : subboxTail N d hb 8 ![14,16,16]≤(3222537621/125000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(525763178143/500000000000:ℝ)) (E:=(3222537621/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n42568 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n42655 : subboxRatio N d hb 7 ![16,16,16]≤(27396168731/25000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![7,16,16]) (c₂:=![14,16,16])
    (A:=(1082215698553/1000000000000:ℝ)) (P:=(27396168731/25000000000:ℝ)) (Y:=(414661753/250000000000:ℝ)) (E:=(3222537621/125000000000:ℝ)) (C:=(50087806021/125000000000:ℝ)) (L:=(332311959/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n42557 N d hb hSeed) (n40330 N d hb hSeed) (n42573 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n42664 : subboxTail N d hb 14 ![16,16,16]≤(2216988521/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(6085880107/200000000000:ℝ)) (B:=(2216988521/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n40426 N d hb hSeed) (by norm_num)

private theorem n42665 : subboxRatio N d hb 8 ![16,16,16]≤(530401250537/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(525763178143/500000000000:ℝ)) (P:=(530401250537/500000000000:ℝ)) (Y:=(2216988521/1000000000000:ℝ)) (E:=(6085880107/200000000000:ℝ)) (C:=(208830223637/500000000000:ℝ)) (L:=(925948417/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n42568 N d hb hSeed) (n42664 N d hb hSeed) (n40426 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n42673 : subboxTail N d hb 8 ![16,16,16]≤(30429400527/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(530401250537/500000000000:ℝ)) (E:=(30429400527/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n42665 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n44797 : subboxTail N d hb 14 ![16,16,16]≤(55424713/25000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(30429400527/1000000000000:ℝ)) (B:=(55424713/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n42673 N d hb hSeed) (by norm_num)

private theorem n44798 : subboxTail N d hb 7 ![16,16,16]≤(47986750347/1000000000000:ℝ) :=
  tail_R3_cap N d hb ![16,16,16] (t:=7) (P:=(27396168731/25000000000:ℝ)) (E:=(47986750347/1000000000000:ℝ)) (C:=(55424713/25000000000:ℝ)) (by norm_num) (by norm_num) (n42655 N d hb hSeed) (n44797 N d hb hSeed) (by norm_num)

private theorem n46951 : subboxRatio N d hb 8 ![16,16,16]≤(106094071349/100000000000:ℝ) :=
  ratio_final_sharp N d hb ![16,16,16] (m:=7) (n:=8) (P:=(106094071349/100000000000:ℝ)) (Y:=(30429400527/1000000000000:ℝ)) (E:=(47986750347/1000000000000:ℝ)) (C:=(6536066423/250000000000:ℝ)) (L:=(198888583/250000000000:ℝ)) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n42673 N d hb hSeed) (n44798 N d hb hSeed) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem wide0_ratio : subboxRatio N d hb 8 ![16,16,16]≤(106094071349/100000000000:ℝ) :=
  n46951 N d hb hSeed

end TruthMines.Results.YangMills4DMassGap.SubboxThreshold
