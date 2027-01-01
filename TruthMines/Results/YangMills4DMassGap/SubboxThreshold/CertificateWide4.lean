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
  (hSeed:subboxRatio N d hb 4 ![8,8,8]≤(518487670213/500000000000:ℝ))

include hSeed
private theorem n184762 : subboxTail N d hb 4 ![8,8,8]≤(18493993511/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,8] (t:=4) (P:=(518487670213/500000000000:ℝ)) (E:=(18493993511/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n184763 : subboxTail N d hb 5 ![8,8,8]≤(6820062839/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,8] (s:=4) (t:=5) (Y:=(18493993511/1000000000000:ℝ)) (B:=(6820062839/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n184762 N d hb hSeed) (by norm_num)

private theorem n184764 : subboxRatio N d hb 5 ![8,8,8]≤(126710829867/125000000000:ℝ) :=
  ratio_from_tail N d hb ![8,8,8] (t:=5) (Y:=(6820062839/1000000000000:ℝ)) (P:=(126710829867/125000000000:ℝ)) (n184763 N d hb hSeed) (by norm_num)

private theorem n184847 : subboxTail N d hb 8 ![8,8,8]≤(85506949/250000000000:ℝ) :=
  tail_R1 N d hb ![8,8,8] (s:=4) (t:=8) (Y:=(18493993511/1000000000000:ℝ)) (B:=(85506949/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n184762 N d hb hSeed) (by norm_num)

private theorem n184848 : subboxRatio N d hb 4 ![8,8,10]≤(523414783301/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![4,8,8]) (c₂:=![8,8,8])
    (A:=(518487670213/500000000000:ℝ)) (P:=(523414783301/500000000000:ℝ)) (Y:=(85506949/250000000000:ℝ)) (E:=(18493993511/1000000000000:ℝ)) (C:=(67996311503/500000000000:ℝ)) (L:=(46513257/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hSeed) (n184847 N d hb hSeed) (n184762 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n184849 : subboxTail N d hb 4 ![8,8,10]≤(117138173/5000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=4) (P:=(523414783301/500000000000:ℝ)) (E:=(117138173/5000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n184848 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n184852 : subboxTail N d hb 8 ![8,8,10]≤(548854063/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=4) (t:=8) (Y:=(117138173/5000000000:ℝ)) (B:=(548854063/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n184849 N d hb hSeed) (by norm_num)

private theorem n184853 : subboxRatio N d hb 5 ![8,8,10]≤(203549968439/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(126710829867/125000000000:ℝ)) (P:=(203549968439/200000000000:ℝ)) (Y:=(548854063/1000000000000:ℝ)) (E:=(117138173/5000000000:ℝ)) (C:=(153060885279/1000000000000:ℝ)) (L:=(10501011/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n184764 N d hb hSeed) (n184852 N d hb hSeed) (n184849 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n184855 : subboxTail N d hb 5 ![8,8,10]≤(4437810117/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(203549968439/200000000000:ℝ)) (E:=(4437810117/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n184853 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n185034 : subboxTail N d hb 8 ![8,8,10]≤(130334067/250000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(4437810117/500000000000:ℝ)) (B:=(130334067/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n184855 N d hb hSeed) (by norm_num)

private theorem n185035 : subboxRatio N d hb 4 ![8,10,10]≤(264870576173/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![4,8,10]) (c₂:=![8,8,10])
    (A:=(523414783301/500000000000:ℝ)) (P:=(264870576173/250000000000:ℝ)) (Y:=(130334067/250000000000:ℝ)) (E:=(4437810117/500000000000:ℝ)) (C:=(75552613003/500000000000:ℝ)) (L:=(39388317/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n184848 N d hb hSeed) (n185034 N d hb hSeed) (n184855 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n185037 : subboxTail N d hb 4 ![8,10,10]≤(29767506113/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=4) (P:=(264870576173/250000000000:ℝ)) (E:=(29767506113/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n185035 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n185040 : subboxTail N d hb 8 ![8,10,10]≤(886104421/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=4) (t:=8) (Y:=(29767506113/1000000000000:ℝ)) (B:=(886104421/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n185037 N d hb hSeed) (by norm_num)

private theorem n185041 : subboxRatio N d hb 5 ![8,10,10]≤(1023212268493/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(203549968439/200000000000:ℝ)) (P:=(1023212268493/1000000000000:ℝ)) (Y:=(886104421/1000000000000:ℝ)) (E:=(29767506113/1000000000000:ℝ)) (C:=(172532623409/1000000000000:ℝ)) (L:=(119439/781250000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n184853 N d hb hSeed) (n185040 N d hb hSeed) (n185037 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n185044 : subboxTail N d hb 5 ![8,10,10]≤(5803849021/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(1023212268493/1000000000000:ℝ)) (E:=(5803849021/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n185041 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n185241 : subboxTail N d hb 8 ![8,10,10]≤(800928529/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(5803849021/500000000000:ℝ)) (B:=(800928529/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n185044 N d hb hSeed) (by norm_num)

private theorem n185242 : subboxRatio N d hb 5 ![8,10,12]≤(1027953030067/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=12)
    (a:=![8,8,10]) (b:=![8,10,12]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(203549968439/200000000000:ℝ)) (P:=(1027953030067/1000000000000:ℝ)) (Y:=(800928529/1000000000000:ℝ)) (E:=(5803849021/500000000000:ℝ)) (C:=(2830068073/100000000000:ℝ)) (L:=(11333411/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n184853 N d hb hSeed) (n185241 N d hb hSeed) (n185044 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n185332 : subboxRatio N d hb 4 ![10,10,10]≤(107582899943/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![4,10,10]) (c₂:=![8,10,10])
    (A:=(264870576173/250000000000:ℝ)) (P:=(107582899943/100000000000:ℝ)) (Y:=(800928529/1000000000000:ℝ)) (E:=(5803849021/500000000000:ℝ)) (C:=(168228061659/1000000000000:ℝ)) (L:=(134738653/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n185035 N d hb hSeed) (n185241 N d hb hSeed) (n185044 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n185335 : subboxTail N d hb 4 ![10,10,10]≤(18984579711/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=4) (P:=(107582899943/100000000000:ℝ)) (E:=(18984579711/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n185332 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n185338 : subboxTail N d hb 8 ![10,10,10]≤(360414267/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=4) (t:=8) (Y:=(18984579711/500000000000:ℝ)) (B:=(360414267/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n185335 N d hb hSeed) (by norm_num)

private theorem n185339 : subboxRatio N d hb 5 ![10,10,10]≤(1030664354129/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1023212268493/1000000000000:ℝ)) (P:=(1030664354129/1000000000000:ℝ)) (Y:=(360414267/250000000000:ℝ)) (E:=(18984579711/500000000000:ℝ)) (C:=(2435709581/12500000000:ℝ)) (L:=(140458317/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n185041 N d hb hSeed) (n185338 N d hb hSeed) (n185335 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n185343 : subboxTail N d hb 5 ![10,10,10]≤(7667891491/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1030664354129/1000000000000:ℝ)) (E:=(7667891491/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n185339 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n185344 : subboxTail N d hb 6 ![10,10,10]≤(1662597617/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(7667891491/500000000000:ℝ)) (B:=(1662597617/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n185343 N d hb hSeed) (by norm_num)

private theorem n185345 : subboxRatio N d hb 6 ![10,10,10]≤(101334500863/100000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(1662597617/250000000000:ℝ)) (P:=(101334500863/100000000000:ℝ)) (n185344 N d hb hSeed) (by norm_num)

private theorem n185347 : subboxTail N d hb 7 ![10,10,10]≤(1441977023/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(7667891491/500000000000:ℝ)) (B:=(1441977023/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n185343 N d hb hSeed) (by norm_num)

private theorem n185348 : subboxRatio N d hb 7 ![10,10,10]≤(1005776225283/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(1441977023/500000000000:ℝ)) (P:=(1005776225283/1000000000000:ℝ)) (n185347 N d hb hSeed) (by norm_num)

private theorem n185766 : subboxTail N d hb 8 ![10,10,10]≤(1250631971/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(7667891491/500000000000:ℝ)) (B:=(1250631971/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n185343 N d hb hSeed) (by norm_num)

private theorem n185767 : subboxRatio N d hb 5 ![10,10,12]≤(518458035451/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=12)
    (a:=![8,10,10]) (b:=![10,10,12]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1023212268493/1000000000000:ℝ)) (P:=(518458035451/500000000000:ℝ)) (Y:=(1250631971/1000000000000:ℝ)) (E:=(7667891491/500000000000:ℝ)) (C:=(17682137677/500000000000:ℝ)) (L:=(44227693/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n185041 N d hb hSeed) (n185766 N d hb hSeed) (n185343 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n185770 : subboxTail N d hb 5 ![10,10,12]≤(2308041047/125000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=5) (P:=(518458035451/500000000000:ℝ)) (E:=(2308041047/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n185767 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n185774 : subboxTail N d hb 10 ![10,10,12]≤(340931423/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=5) (t:=10) (Y:=(2308041047/125000000000:ℝ)) (B:=(340931423/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n185770 N d hb hSeed) (by norm_num)

private theorem n185775 : subboxRatio N d hb 6 ![10,10,12]≤(1016380810641/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(101334500863/100000000000:ℝ)) (P:=(1016380810641/1000000000000:ℝ)) (Y:=(340931423/1000000000000:ℝ)) (E:=(2308041047/125000000000:ℝ)) (C:=(101275270243/500000000000:ℝ)) (L:=(69055843/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n185345 N d hb hSeed) (n185774 N d hb hSeed) (n185770 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n185777 : subboxTail N d hb 6 ![10,10,12]≤(819095483/100000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(1016380810641/1000000000000:ℝ)) (E:=(819095483/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n185775 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n185781 : subboxTail N d hb 8 ![10,10,12]≤(1651122801/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=8) (Y:=(819095483/100000000000:ℝ)) (B:=(1651122801/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n185777 N d hb hSeed) (by norm_num)

private theorem n185782 : subboxRatio N d hb 8 ![10,10,12]≤(1003304971809/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(1651122801/1000000000000:ℝ)) (P:=(1003304971809/1000000000000:ℝ)) (n185781 N d hb hSeed) (by norm_num)

private theorem n186115 : subboxTail N d hb 10 ![10,10,12]≤(20801959/62500000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(819095483/100000000000:ℝ)) (B:=(20801959/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n185777 N d hb hSeed) (by norm_num)

private theorem n186116 : subboxRatio N d hb 6 ![10,10,14]≤(509596842549/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,10,10]) (b:=![10,10,14]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(101334500863/100000000000:ℝ)) (P:=(509596842549/500000000000:ℝ)) (Y:=(20801959/62500000000:ℝ)) (E:=(819095483/100000000000:ℝ)) (C:=(40634010431/1000000000000:ℝ)) (L:=(845267/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n185345 N d hb hSeed) (n186115 N d hb hSeed) (n185777 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n186119 : subboxTail N d hb 6 ![10,10,14]≤(599857911/62500000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=6) (P:=(509596842549/500000000000:ℝ)) (E:=(599857911/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n186116 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n186123 : subboxTail N d hb 10 ![10,10,14]≤(216729133/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=6) (t:=10) (Y:=(599857911/62500000000:ℝ)) (B:=(216729133/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n186119 N d hb hSeed) (by norm_num)

private theorem n186124 : subboxRatio N d hb 7 ![10,10,14]≤(504344054103/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=10) (v:=14)
    (a:=![10,10,10]) (b:=![10,10,14]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(1005776225283/1000000000000:ℝ)) (P:=(504344054103/500000000000:ℝ)) (Y:=(216729133/500000000000:ℝ)) (E:=(599857911/62500000000:ℝ)) (C:=(45162597889/1000000000000:ℝ)) (L:=(19576101/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n185348 N d hb hSeed) (n186123 N d hb hSeed) (n186119 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n186127 : subboxTail N d hb 7 ![10,10,14]≤(2172068041/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=7) (P:=(504344054103/500000000000:ℝ)) (E:=(2172068041/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n186124 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n186217 : subboxRatio N d hb 5 ![10,12,12]≤(1044733433581/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=8) (v:=12)
    (a:=![8,10,12]) (b:=![10,12,12]) (c₁:=![5,10,12]) (c₂:=![10,10,12])
    (A:=(1027953030067/1000000000000:ℝ)) (P:=(1044733433581/1000000000000:ℝ)) (Y:=(1651122801/1000000000000:ℝ)) (E:=(819095483/100000000000:ℝ)) (C:=(2031700521/50000000000:ℝ)) (L:=(67091741/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n185242 N d hb hSeed) (n185781 N d hb hSeed) (n185777 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n186222 : subboxTail N d hb 5 ![10,12,12]≤(11188958699/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=5) (P:=(1044733433581/1000000000000:ℝ)) (E:=(11188958699/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n186217 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n186227 : subboxTail N d hb 10 ![10,12,12]≤(125192797/250000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=5) (t:=10) (Y:=(11188958699/500000000000:ℝ)) (B:=(125192797/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n186222 N d hb hSeed) (by norm_num)

private theorem n186228 : subboxRatio N d hb 6 ![10,12,12]≤(1020190070409/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1016380810641/1000000000000:ℝ)) (P:=(1020190070409/1000000000000:ℝ)) (Y:=(125192797/250000000000:ℝ)) (E:=(11188958699/500000000000:ℝ)) (C:=(218739828309/1000000000000:ℝ)) (L:=(109538603/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n185775 N d hb hSeed) (n186227 N d hb hSeed) (n186222 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n186232 : subboxTail N d hb 6 ![10,12,12]≤(10096064197/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1020190070409/1000000000000:ℝ)) (E:=(10096064197/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n186228 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n186591 : subboxTail N d hb 10 ![10,10,14]≤(211128237/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=7) (t:=10) (Y:=(2172068041/500000000000:ℝ)) (B:=(211128237/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n186127 N d hb hSeed) (by norm_num)

private theorem n186592 : subboxRatio N d hb 7 ![10,10,16]≤(1009935885571/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=10) (v:=16)
    (a:=![10,10,10]) (b:=![10,10,16]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(1005776225283/1000000000000:ℝ)) (P:=(1009935885571/1000000000000:ℝ)) (Y:=(211128237/500000000000:ℝ)) (E:=(2172068041/500000000000:ℝ)) (C:=(4724064249/500000000000:ℝ)) (L:=(3989533/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n185348 N d hb hSeed) (n186591 N d hb hSeed) (n186127 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n186596 : subboxTail N d hb 7 ![10,10,16]≤(4968065403/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=7) (P:=(1009935885571/1000000000000:ℝ)) (E:=(4968065403/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n186592 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n186601 : subboxTail N d hb 12 ![10,10,16]≤(112358727/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=7) (t:=12) (Y:=(4968065403/1000000000000:ℝ)) (B:=(112358727/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n186596 N d hb hSeed) (by norm_num)

private theorem n186602 : subboxRatio N d hb 8 ![10,10,16]≤(1004554083101/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1003304971809/1000000000000:ℝ)) (P:=(1004554083101/1000000000000:ℝ)) (Y:=(112358727/1000000000000:ℝ)) (E:=(4968065403/1000000000000:ℝ)) (C:=(12063563459/250000000000:ℝ)) (L:=(2710893/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n185782 N d hb hSeed) (n186601 N d hb hSeed) (n186596 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n186605 : subboxTail N d hb 8 ![10,10,16]≤(2277053357/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(1004554083101/1000000000000:ℝ)) (E:=(2277053357/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n186602 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n186709 : subboxTail N d hb 10 ![10,12,12]≤(117903541/250000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(10096064197/1000000000000:ℝ)) (B:=(117903541/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n186232 N d hb hSeed) (by norm_num)

private theorem n186710 : subboxRatio N d hb 6 ![10,12,14]≤(1023660986207/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,10,12]) (b:=![10,12,14]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1016380810641/1000000000000:ℝ)) (P:=(1023660986207/1000000000000:ℝ)) (Y:=(117903541/250000000000:ℝ)) (E:=(10096064197/1000000000000:ℝ)) (C:=(46712674841/1000000000000:ℝ)) (L:=(22030359/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n185775 N d hb hSeed) (n186709 N d hb hSeed) (n186232 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n186812 : subboxRatio N d hb 5 ![12,12,12]≤(131800805561/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![5,12,12]) (c₂:=![10,12,12])
    (A:=(1044733433581/1000000000000:ℝ)) (P:=(131800805561/125000000000:ℝ)) (Y:=(117903541/250000000000:ℝ)) (E:=(10096064197/1000000000000:ℝ)) (C:=(216131151943/1000000000000:ℝ)) (L:=(6370657/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n186217 N d hb hSeed) (n186709 N d hb hSeed) (n186232 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n186818 : subboxTail N d hb 5 ![12,12,12]≤(5444676579/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=5) (P:=(131800805561/125000000000:ℝ)) (E:=(5444676579/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n186812 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n186823 : subboxTail N d hb 10 ![12,12,12]≤(741112577/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=5) (t:=10) (Y:=(5444676579/200000000000:ℝ)) (B:=(741112577/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n186818 N d hb hSeed) (by norm_num)

private theorem n186824 : subboxRatio N d hb 6 ![12,12,12]≤(64063001017/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1020190070409/1000000000000:ℝ)) (P:=(64063001017/62500000000:ℝ)) (Y:=(741112577/1000000000000:ℝ)) (E:=(5444676579/200000000000:ℝ)) (C:=(236579351389/1000000000000:ℝ)) (L:=(43832983/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n186228 N d hb hSeed) (n186823 N d hb hSeed) (n186818 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n186830 : subboxTail N d hb 6 ![12,12,12]≤(1563245469/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(64063001017/62500000000:ℝ)) (E:=(1563245469/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n186824 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n186831 : subboxTail N d hb 7 ![12,12,12]≤(602518001/100000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(1563245469/125000000000:ℝ)) (B:=(602518001/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n186830 N d hb hSeed) (by norm_num)

private theorem n186832 : subboxRatio N d hb 7 ![12,12,12]≤(202417332563/200000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(602518001/100000000000:ℝ)) (P:=(202417332563/200000000000:ℝ)) (n186831 N d hb hSeed) (by norm_num)

private theorem n186834 : subboxTail N d hb 8 ![12,12,12]≤(2902838587/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(1563245469/125000000000:ℝ)) (B:=(2902838587/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n186830 N d hb hSeed) (by norm_num)

private theorem n186835 : subboxRatio N d hb 8 ![12,12,12]≤(502907051823/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(2902838587/1000000000000:ℝ)) (P:=(502907051823/500000000000:ℝ)) (n186834 N d hb hSeed) (by norm_num)

private theorem n187330 : subboxTail N d hb 10 ![12,12,12]≤(673796281/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(1563245469/125000000000:ℝ)) (B:=(673796281/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n186830 N d hb hSeed) (by norm_num)

private theorem n187331 : subboxRatio N d hb 6 ![12,12,14]≤(128664078739/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,12,12]) (b:=![12,12,14]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1020190070409/1000000000000:ℝ)) (P:=(128664078739/125000000000:ℝ)) (Y:=(673796281/1000000000000:ℝ)) (E:=(1563245469/125000000000:ℝ)) (C:=(53877997279/1000000000000:ℝ)) (L:=(18151397/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n186228 N d hb hSeed) (n187330 N d hb hSeed) (n186830 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n187334 : subboxTail N d hb 6 ![12,12,14]≤(14659464597/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=6) (P:=(128664078739/125000000000:ℝ)) (E:=(14659464597/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n187331 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n187340 : subboxTail N d hb 12 ![12,12,14]≤(214899903/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=6) (t:=12) (Y:=(14659464597/1000000000000:ℝ)) (B:=(214899903/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n187334 N d hb hSeed) (by norm_num)

private theorem n187341 : subboxRatio N d hb 7 ![12,12,14]≤(1014316174487/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(202417332563/200000000000:ℝ)) (P:=(1014316174487/1000000000000:ℝ)) (Y:=(214899903/1000000000000:ℝ)) (E:=(14659464597/1000000000000:ℝ)) (C:=(244740609251/1000000000000:ℝ)) (L:=(52594733/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n186832 N d hb hSeed) (n187340 N d hb hSeed) (n187334 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n187343 : subboxTail N d hb 7 ![12,12,14]≤(7158454049/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=7) (P:=(1014316174487/1000000000000:ℝ)) (E:=(7158454049/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n187341 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n187344 : subboxTail N d hb 8 ![12,12,14]≤(353480001/100000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=7) (t:=8) (Y:=(7158454049/1000000000000:ℝ)) (B:=(353480001/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n187343 N d hb hSeed) (by norm_num)

private theorem n187345 : subboxRatio N d hb 8 ![12,12,14]≤(62942630927/62500000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,14] (t:=8) (Y:=(353480001/100000000000:ℝ)) (P:=(62942630927/62500000000:ℝ)) (n187344 N d hb hSeed) (by norm_num)

private theorem n187733 : subboxTail N d hb 12 ![12,12,14]≤(210158651/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=7) (t:=12) (Y:=(7158454049/1000000000000:ℝ)) (B:=(210158651/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n187343 N d hb hSeed) (by norm_num)

private theorem n187734 : subboxRatio N d hb 7 ![12,12,16]≤(10164199739/10000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(202417332563/200000000000:ℝ)) (P:=(10164199739/10000000000:ℝ)) (Y:=(210158651/1000000000000:ℝ)) (E:=(7158454049/1000000000000:ℝ)) (C:=(59454184217/1000000000000:ℝ)) (L:=(12494811/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n186832 N d hb hSeed) (n187733 N d hb hSeed) (n187343 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n187737 : subboxTail N d hb 7 ![12,12,16]≤(821054041/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=7) (P:=(10164199739/10000000000:ℝ)) (E:=(821054041/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n187734 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n187742 : subboxTail N d hb 12 ![12,12,16]≤(265850373/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=7) (t:=12) (Y:=(821054041/100000000000:ℝ)) (B:=(265850373/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n187737 N d hb hSeed) (by norm_num)

private theorem n187743 : subboxRatio N d hb 8 ![12,12,16]≤(126012455163/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(502907051823/500000000000:ℝ)) (P:=(126012455163/125000000000:ℝ)) (Y:=(265850373/1000000000000:ℝ)) (E:=(821054041/100000000000:ℝ)) (C:=(64300214969/1000000000000:ℝ)) (L:=(4273559/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n186835 N d hb hSeed) (n187742 N d hb hSeed) (n187737 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n187746 : subboxTail N d hb 8 ![12,12,16]≤(1012471769/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(126012455163/125000000000:ℝ)) (E:=(1012471769/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n187743 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n187855 : subboxTail N d hb 10 ![12,12,14]≤(86189837/100000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=7) (t:=10) (Y:=(7158454049/1000000000000:ℝ)) (B:=(86189837/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n187343 N d hb hSeed) (by norm_num)

private theorem n187856 : subboxRatio N d hb 6 ![12,14,14]≤(16163678491/15625000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=10) (v:=14)
    (a:=![10,12,14]) (b:=![12,14,14]) (c₁:=![6,12,14]) (c₂:=![12,12,14])
    (A:=(1023660986207/1000000000000:ℝ)) (P:=(16163678491/15625000000:ℝ)) (Y:=(86189837/100000000000:ℝ)) (E:=(7158454049/1000000000000:ℝ)) (C:=(59454184133/1000000000000:ℝ)) (L:=(6405433/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n186710 N d hb hSeed) (n187855 N d hb hSeed) (n187343 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n187862 : subboxTail N d hb 6 ![12,14,14]≤(68971347/4000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=6) (P:=(16163678491/15625000000:ℝ)) (E:=(68971347/4000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n187856 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n187868 : subboxTail N d hb 12 ![12,14,14]≤(14865771/50000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=6) (t:=12) (Y:=(68971347/4000000000:ℝ)) (B:=(14865771/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n187862 N d hb hSeed) (by norm_num)

private theorem n187869 : subboxRatio N d hb 7 ![12,14,14]≤(203399322383/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1014316174487/1000000000000:ℝ)) (P:=(203399322383/200000000000:ℝ)) (Y:=(14865771/50000000000:ℝ)) (E:=(68971347/4000000000:ℝ)) (C:=(258346692527/1000000000000:ℝ)) (L:=(15362091/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n187341 N d hb hSeed) (n187868 N d hb hSeed) (n187862 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n187874 : subboxTail N d hb 7 ![12,14,14]≤(1699783961/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(203399322383/200000000000:ℝ)) (E:=(1699783961/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n187869 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n187875 : subboxTail N d hb 8 ![12,14,14]≤(4300892129/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=8) (Y:=(1699783961/200000000000:ℝ)) (B:=(4300892129/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n187874 N d hb hSeed) (by norm_num)

private theorem n187876 : subboxRatio N d hb 8 ![12,14,14]≤(252155070483/250000000000:ℝ) :=
  ratio_from_tail N d hb ![12,14,14] (t:=8) (Y:=(4300892129/1000000000000:ℝ)) (P:=(252155070483/250000000000:ℝ)) (n187875 N d hb hSeed) (by norm_num)

private theorem n188144 : subboxTail N d hb 12 ![12,14,14]≤(282057613/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(1699783961/200000000000:ℝ)) (B:=(282057613/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n187874 N d hb hSeed) (by norm_num)

private theorem n188145 : subboxRatio N d hb 7 ![12,14,16]≤(509749032949/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1014316174487/1000000000000:ℝ)) (P:=(509749032949/500000000000:ℝ)) (Y:=(282057613/1000000000000:ℝ)) (E:=(1699783961/200000000000:ℝ)) (C:=(13116237489/200000000000:ℝ)) (L:=(18497673/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n187341 N d hb hSeed) (n188144 N d hb hSeed) (n187874 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n188148 : subboxTail N d hb 7 ![12,14,16]≤(9749959709/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=7) (P:=(509749032949/500000000000:ℝ)) (E:=(9749959709/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n188145 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n188153 : subboxTail N d hb 12 ![12,14,16]≤(178462211/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=7) (t:=12) (Y:=(9749959709/1000000000000:ℝ)) (B:=(178462211/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n188148 N d hb hSeed) (by norm_num)

private theorem n188154 : subboxRatio N d hb 8 ![12,14,16]≤(1009908779131/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(62942630927/62500000000:ℝ)) (P:=(1009908779131/1000000000000:ℝ)) (Y:=(178462211/500000000000:ℝ)) (E:=(9749959709/1000000000000:ℝ)) (C:=(35467351533/500000000000:ℝ)) (L:=(25318327/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n187345 N d hb hSeed) (n188153 N d hb hSeed) (n188148 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n188157 : subboxTail N d hb 8 ![12,14,16]≤(2477255591/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(1009908779131/1000000000000:ℝ)) (E:=(2477255591/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n188154 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n188158 : subboxTail N d hb 9 ![12,14,16]≤(318996507/125000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=9) (Y:=(2477255591/500000000000:ℝ)) (B:=(318996507/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n188157 N d hb hSeed) (by norm_num)

private theorem n188266 : subboxRatio N d hb 6 ![14,14,14]≤(16259421497/15625000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![6,14,14]) (c₂:=![12,14,14])
    (A:=(16163678491/15625000000:ℝ)) (P:=(16259421497/15625000000:ℝ)) (Y:=(282057613/1000000000000:ℝ)) (E:=(1699783961/200000000000:ℝ)) (C:=(3201103019/12500000000:ℝ)) (L:=(36115819/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n187856 N d hb hSeed) (n188144 N d hb hSeed) (n187874 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n188274 : subboxTail N d hb 6 ![14,14,14]≤(812394483/40000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=6) (P:=(16259421497/15625000000:ℝ)) (E:=(812394483/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n188266 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n188280 : subboxTail N d hb 12 ![14,14,14]≤(206245249/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=6) (t:=12) (Y:=(812394483/40000000000:ℝ)) (B:=(206245249/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n188274 N d hb hSeed) (by norm_num)

private theorem n188281 : subboxRatio N d hb 7 ![14,14,14]≤(204046665477/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(203399322383/200000000000:ℝ)) (P:=(204046665477/200000000000:ℝ)) (Y:=(206245249/500000000000:ℝ)) (E:=(812394483/40000000000:ℝ)) (C:=(27283640903/100000000000:ℝ)) (L:=(56271213/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n187869 N d hb hSeed) (n188280 N d hb hSeed) (n188274 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n188289 : subboxTail N d hb 7 ![14,14,14]≤(5058849657/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(204046665477/200000000000:ℝ)) (E:=(5058849657/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n188281 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n188417 : subboxTail N d hb 14 ![12,14,16]≤(46261683/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=14) (Y:=(2477255591/500000000000:ℝ)) (B:=(46261683/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n188157 N d hb hSeed) (by norm_num)

private theorem n188418 : subboxRatio N d hb 7 ![12,16,16]≤(40895894859/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![12,14,16]) (b:=![12,16,16]) (c₁:=![7,12,16]) (c₂:=![12,14,16])
    (A:=(509749032949/500000000000:ℝ)) (P:=(40895894859/40000000000:ℝ)) (Y:=(46261683/500000000000:ℝ)) (E:=(2477255591/500000000000:ℝ)) (C:=(265307913231/1000000000000:ℝ)) (L:=(24547181/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n188145 N d hb hSeed) (n188417 N d hb hSeed) (n188157 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n188423 : subboxTail N d hb 7 ![12,16,16]≤(2800022631/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,16,16] (t:=7) (P:=(40895894859/40000000000:ℝ)) (E:=(2800022631/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n188418 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n188428 : subboxTail N d hb 12 ![12,16,16]≤(452697757/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,16,16] (s:=7) (t:=12) (Y:=(2800022631/250000000000:ℝ)) (B:=(452697757/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n188423 N d hb hSeed) (by norm_num)

private theorem n188429 : subboxRatio N d hb 8 ![12,16,16]≤(1011389088953/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,16]) (b:=![12,16,16]) (c₁:=![8,12,16]) (c₂:=![12,16,16])
    (A:=(126012455163/125000000000:ℝ)) (P:=(1011389088953/1000000000000:ℝ)) (Y:=(452697757/1000000000000:ℝ)) (E:=(2800022631/250000000000:ℝ)) (C:=(76783772861/1000000000000:ℝ)) (L:=(34759841/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n187743 N d hb hSeed) (n188428 N d hb hSeed) (n188423 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n188566 : subboxTail N d hb 12 ![14,14,14]≤(5942377/15625000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=12) (Y:=(5058849657/500000000000:ℝ)) (B:=(5942377/15625000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n188289 N d hb hSeed) (by norm_num)

private theorem n188567 : subboxRatio N d hb 7 ![14,14,16]≤(511608275473/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(203399322383/200000000000:ℝ)) (P:=(511608275473/500000000000:ℝ)) (Y:=(5942377/15625000000:ℝ)) (E:=(5058849657/500000000000:ℝ)) (C:=(72451390551/1000000000000:ℝ)) (L:=(13777071/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n187869 N d hb hSeed) (n188566 N d hb hSeed) (n188289 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n188570 : subboxTail N d hb 7 ![14,14,16]≤(5804920067/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(511608275473/500000000000:ℝ)) (E:=(5804920067/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n188567 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n188575 : subboxTail N d hb 12 ![14,14,16]≤(240729477/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=12) (Y:=(5804920067/500000000000:ℝ)) (B:=(240729477/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n188570 N d hb hSeed) (by norm_num)

private theorem n188576 : subboxRatio N d hb 8 ![14,14,16]≤(506060692329/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(252155070483/250000000000:ℝ)) (P:=(506060692329/500000000000:ℝ)) (Y:=(240729477/500000000000:ℝ)) (E:=(5804920067/500000000000:ℝ)) (C:=(9797075067/125000000000:ℝ)) (L:=(9433779/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n187876 N d hb hSeed) (n188575 N d hb hSeed) (n188570 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n188579 : subboxTail N d hb 8 ![14,14,16]≤(6060914967/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(506060692329/500000000000:ℝ)) (E:=(6060914967/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n188576 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n188708 : subboxTail N d hb 12 ![14,14,16]≤(94370723/200000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(6060914967/1000000000000:ℝ)) (B:=(94370723/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n188579 N d hb hSeed) (by norm_num)

private theorem n188709 : subboxRatio N d hb 7 ![14,16,16]≤(256672356003/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,16]) (b:=![14,16,16]) (c₁:=![7,14,16]) (c₂:=![14,14,16])
    (A:=(509749032949/500000000000:ℝ)) (P:=(256672356003/250000000000:ℝ)) (Y:=(94370723/200000000000:ℝ)) (E:=(6060914967/1000000000000:ℝ)) (C:=(3041089/39062500:ℝ)) (L:=(3673469/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n188145 N d hb hSeed) (n188708 N d hb hSeed) (n188579 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n188715 : subboxTail N d hb 7 ![14,16,16]≤(13347089297/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=7) (P:=(256672356003/250000000000:ℝ)) (E:=(13347089297/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n188709 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n188720 : subboxTail N d hb 12 ![14,16,16]≤(611472557/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=7) (t:=12) (Y:=(13347089297/1000000000000:ℝ)) (B:=(611472557/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n188715 N d hb hSeed) (by norm_num)

private theorem n188721 : subboxRatio N d hb 8 ![14,16,16]≤(1014007019239/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1009908779131/1000000000000:ℝ)) (P:=(1014007019239/1000000000000:ℝ)) (Y:=(611472557/1000000000000:ℝ)) (E:=(13347089297/1000000000000:ℝ)) (C:=(16975490007/200000000000:ℝ)) (L:=(51900231/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n188154 N d hb hSeed) (n188720 N d hb hSeed) (n188715 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n188728 : subboxTail N d hb 8 ![14,16,16]≤(700385317/100000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1014007019239/1000000000000:ℝ)) (E:=(700385317/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n188721 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n188855 : subboxTail N d hb 14 ![14,16,16]≤(169566403/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(700385317/100000000000:ℝ)) (B:=(169566403/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n188728 N d hb hSeed) (by norm_num)

private theorem n188856 : subboxRatio N d hb 7 ![16,16,16]≤(515354532159/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![7,16,16]) (c₂:=![14,16,16])
    (A:=(256672356003/250000000000:ℝ)) (P:=(515354532159/500000000000:ℝ)) (Y:=(169566403/1000000000000:ℝ)) (E:=(700385317/100000000000:ℝ)) (C:=(14464527869/50000000000:ℝ)) (L:=(49053959/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n188709 N d hb hSeed) (n188855 N d hb hSeed) (n188728 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n188864 : subboxTail N d hb 7 ![16,16,16]≤(15358153877/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=7) (P:=(515354532159/500000000000:ℝ)) (E:=(15358153877/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n188856 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n188869 : subboxTail N d hb 12 ![16,16,16]≤(194449527/250000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=7) (t:=12) (Y:=(15358153877/1000000000000:ℝ)) (B:=(194449527/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n188864 N d hb hSeed) (by norm_num)

private theorem n188870 : subboxRatio N d hb 8 ![16,16,16]≤(1016194494231/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1011389088953/1000000000000:ℝ)) (P:=(1016194494231/1000000000000:ℝ)) (Y:=(194449527/250000000000:ℝ)) (E:=(15358153877/1000000000000:ℝ)) (C:=(91964940511/1000000000000:ℝ)) (L:=(17882539/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n188429 N d hb hSeed) (n188869 N d hb hSeed) (n188864 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n188881 : subboxTail N d hb 8 ![16,16,16]≤(1619555617/200000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1016194494231/1000000000000:ℝ)) (E:=(1619555617/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n188870 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n189015 : subboxRatio N d hb 5 ![8,8,10]≤(1017720177439/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(126710829867/125000000000:ℝ)) (P:=(1017720177439/1000000000000:ℝ)) (Y:=(130334067/250000000000:ℝ)) (E:=(4437810117/500000000000:ℝ)) (C:=(75552613003/500000000000:ℝ)) (L:=(39388317/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n184764 N d hb hSeed) (n185034 N d hb hSeed) (n184855 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n189017 : subboxTail N d hb 5 ![8,8,10]≤(8860784357/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1017720177439/1000000000000:ℝ)) (E:=(8860784357/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n189015 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n189191 : subboxRatio N d hb 5 ![8,10,10]≤(511542354113/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1017720177439/1000000000000:ℝ)) (P:=(511542354113/500000000000:ℝ)) (Y:=(800928529/1000000000000:ℝ)) (E:=(5803849021/500000000000:ℝ)) (C:=(168228061659/1000000000000:ℝ)) (L:=(134738653/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n189015 N d hb hSeed) (n185241 N d hb hSeed) (n185044 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n189194 : subboxTail N d hb 5 ![8,10,10]≤(1442986533/125000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(511542354113/500000000000:ℝ)) (E:=(1442986533/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n189191 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n189477 : subboxRatio N d hb 5 ![10,10,10]≤(515152571519/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(511542354113/500000000000:ℝ)) (P:=(515152571519/500000000000:ℝ)) (Y:=(1250631971/1000000000000:ℝ)) (E:=(7667891491/500000000000:ℝ)) (C:=(94026958041/500000000000:ℝ)) (L:=(235186239/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n189191 N d hb hSeed) (n185766 N d hb hSeed) (n185343 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n189481 : subboxTail N d hb 5 ![10,10,10]≤(3031210431/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(515152571519/500000000000:ℝ)) (E:=(3031210431/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n189477 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n189482 : subboxTail N d hb 6 ![10,10,10]≤(3278485851/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(3031210431/200000000000:ℝ)) (B:=(3278485851/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n189481 N d hb hSeed) (by norm_num)

private theorem n189483 : subboxRatio N d hb 6 ![10,10,10]≤(506578468641/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(3278485851/500000000000:ℝ)) (P:=(506578468641/500000000000:ℝ)) (n189482 N d hb hSeed) (by norm_num)

private theorem n189892 : subboxRatio N d hb 6 ![10,10,12]≤(203229315009/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(506578468641/500000000000:ℝ)) (P:=(203229315009/200000000000:ℝ)) (Y:=(20801959/62500000000:ℝ)) (E:=(819095483/100000000000:ℝ)) (C:=(50394698649/250000000000:ℝ)) (L:=(67091741/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n189483 N d hb hSeed) (n186115 N d hb hSeed) (n185777 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n189894 : subboxTail N d hb 6 ![10,10,12]≤(252306681/31250000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(203229315009/200000000000:ℝ)) (E:=(252306681/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n189892 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n189903 : subboxTail N d hb 8 ![10,10,12]≤(809856943/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=8) (Y:=(252306681/31250000000:ℝ)) (B:=(809856943/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n189894 N d hb hSeed) (by norm_num)

private theorem n189904 : subboxRatio N d hb 8 ![10,10,12]≤(501621025623/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(809856943/500000000000:ℝ)) (P:=(501621025623/500000000000:ℝ)) (n189903 N d hb hSeed) (by norm_num)

private theorem n190322 : subboxRatio N d hb 6 ![10,12,12]≤(509940016107/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(203229315009/200000000000:ℝ)) (P:=(509940016107/500000000000:ℝ)) (Y:=(117903541/250000000000:ℝ)) (E:=(10096064197/1000000000000:ℝ)) (C:=(216131151943/1000000000000:ℝ)) (L:=(6370657/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n189892 N d hb hSeed) (n186709 N d hb hSeed) (n186232 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n190326 : subboxTail N d hb 6 ![10,12,12]≤(4970499207/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(509940016107/500000000000:ℝ)) (E:=(4970499207/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n190322 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n190665 : subboxTail N d hb 12 ![10,10,16]≤(54328763/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(2277053357/1000000000000:ℝ)) (B:=(54328763/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n186605 N d hb hSeed) (by norm_num)

private theorem n190666 : subboxRatio N d hb 8 ![10,10,16]≤(1004465366883/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(501621025623/500000000000:ℝ)) (P:=(1004465366883/1000000000000:ℝ)) (Y:=(54328763/500000000000:ℝ)) (E:=(2277053357/1000000000000:ℝ)) (C:=(47718480407/1000000000000:ℝ)) (L:=(1296243/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n189904 N d hb hSeed) (n190665 N d hb hSeed) (n186605 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n190669 : subboxTail N d hb 8 ![10,10,16]≤(558173643/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(1004465366883/1000000000000:ℝ)) (E:=(558173643/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n190666 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n190883 : subboxRatio N d hb 6 ![12,12,12]≤(1024570911731/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(509940016107/500000000000:ℝ)) (P:=(1024570911731/1000000000000:ℝ)) (Y:=(673796281/1000000000000:ℝ)) (E:=(1563245469/125000000000:ℝ)) (C:=(116058172137/500000000000:ℝ)) (L:=(156399129/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n190322 N d hb hSeed) (n187330 N d hb hSeed) (n186830 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n190889 : subboxTail N d hb 6 ![12,12,12]≤(122873107/10000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1024570911731/1000000000000:ℝ)) (E:=(122873107/10000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n190883 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n190890 : subboxTail N d hb 7 ![12,12,12]≤(1180491803/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(122873107/10000000000:ℝ)) (B:=(1180491803/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n190889 N d hb hSeed) (by norm_num)

private theorem n190891 : subboxRatio N d hb 7 ![12,12,12]≤(1011839757053/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(1180491803/200000000000:ℝ)) (P:=(1011839757053/1000000000000:ℝ)) (n190890 N d hb hSeed) (by norm_num)

private theorem n190899 : subboxTail N d hb 8 ![12,12,12]≤(1417682977/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(122873107/10000000000:ℝ)) (B:=(1417682977/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n190889 N d hb hSeed) (by norm_num)

private theorem n190900 : subboxRatio N d hb 8 ![12,12,12]≤(1005678771209/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(1417682977/500000000000:ℝ)) (P:=(1005678771209/1000000000000:ℝ)) (n190899 N d hb hSeed) (by norm_num)

private theorem n191354 : subboxTail N d hb 10 ![12,12,12]≤(654276619/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(122873107/10000000000:ℝ)) (B:=(654276619/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n190889 N d hb hSeed) (by norm_num)

private theorem n191355 : subboxRatio N d hb 6 ![12,12,14]≤(1028848130129/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,12,12]) (b:=![12,12,14]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(509940016107/500000000000:ℝ)) (P:=(1028848130129/1000000000000:ℝ)) (Y:=(654276619/1000000000000:ℝ)) (E:=(122873107/10000000000:ℝ)) (C:=(26624077269/500000000000:ℝ)) (L:=(17419511/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n190322 N d hb hSeed) (n191354 N d hb hSeed) (n190889 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n191358 : subboxTail N d hb 6 ![12,12,14]≤(7213533647/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=6) (P:=(1028848130129/1000000000000:ℝ)) (E:=(7213533647/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n191355 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n191369 : subboxTail N d hb 12 ![12,12,14]≤(208140271/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=6) (t:=12) (Y:=(7213533647/500000000000:ℝ)) (B:=(208140271/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n191358 N d hb hSeed) (by norm_num)

private theorem n191370 : subboxRatio N d hb 7 ![12,12,14]≤(507010722903/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1011839757053/1000000000000:ℝ)) (P:=(507010722903/500000000000:ℝ)) (Y:=(208140271/1000000000000:ℝ)) (E:=(7213533647/500000000000:ℝ)) (C:=(60860104639/250000000000:ℝ)) (L:=(25334877/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n190891 N d hb hSeed) (n191369 N d hb hSeed) (n191358 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n191378 : subboxTail N d hb 12 ![12,12,16]≤(257729643/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(1012471769/250000000000:ℝ)) (B:=(257729643/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n187746 N d hb hSeed) (by norm_num)

private theorem n191379 : subboxRatio N d hb 8 ![12,12,14]≤(1006865584437/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1005678771209/1000000000000:ℝ)) (P:=(1006865584437/1000000000000:ℝ)) (Y:=(257729643/1000000000000:ℝ)) (E:=(1012471769/250000000000:ℝ)) (C:=(504534333/2000000000:ℝ)) (L:=(32508363/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n190900 N d hb hSeed) (n191378 N d hb hSeed) (n187746 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n191381 : subboxTail N d hb 8 ![12,12,14]≤(107276021/31250000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1006865584437/1000000000000:ℝ)) (E:=(107276021/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n191379 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n191735 : subboxTail N d hb 12 ![12,12,14]≤(201130973/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(107276021/31250000000:ℝ)) (B:=(201130973/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n191381 N d hb hSeed) (by norm_num)

private theorem n191736 : subboxRatio N d hb 7 ![12,12,16]≤(25401946601/25000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1011839757053/1000000000000:ℝ)) (P:=(25401946601/25000000000:ℝ)) (Y:=(201130973/1000000000000:ℝ)) (E:=(107276021/31250000000:ℝ)) (C:=(29295190331/500000000000:ℝ)) (L:=(589217/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n190891 N d hb hSeed) (n191735 N d hb hSeed) (n191381 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n191739 : subboxTail N d hb 7 ![12,12,16]≤(8039451599/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=7) (P:=(25401946601/25000000000:ℝ)) (E:=(8039451599/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n191736 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n191746 : subboxTail N d hb 12 ![12,12,16]≤(256424541/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=7) (t:=12) (Y:=(8039451599/1000000000000:ℝ)) (B:=(256424541/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n191739 N d hb hSeed) (by norm_num)

private theorem n191747 : subboxRatio N d hb 8 ![12,12,16]≤(1007906937809/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1005678771209/1000000000000:ℝ)) (P:=(1007906937809/1000000000000:ℝ)) (Y:=(256424541/1000000000000:ℝ)) (E:=(8039451599/1000000000000:ℝ)) (C:=(31765561307/500000000000:ℝ)) (L:=(8145469/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n190900 N d hb hSeed) (n191746 N d hb hSeed) (n191739 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n191750 : subboxTail N d hb 8 ![12,12,16]≤(3953530699/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1007906937809/1000000000000:ℝ)) (E:=(3953530699/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n191747 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n191861 : subboxRatio N d hb 7 ![12,14,14]≤(101663842433/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(507010722903/500000000000:ℝ)) (P:=(101663842433/100000000000:ℝ)) (Y:=(282057613/1000000000000:ℝ)) (E:=(1699783961/200000000000:ℝ)) (C:=(3201103019/12500000000:ℝ)) (L:=(36115819/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n191370 N d hb hSeed) (n188144 N d hb hSeed) (n187874 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n191871 : subboxTail N d hb 12 ![12,14,16]≤(87184891/250000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(2477255591/500000000000:ℝ)) (B:=(87184891/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n188157 N d hb hSeed) (by norm_num)

private theorem n191872 : subboxRatio N d hb 8 ![12,14,14]≤(1008331263799/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=9) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1006865584437/1000000000000:ℝ)) (P:=(1008331263799/1000000000000:ℝ)) (Y:=(87184891/250000000000:ℝ)) (E:=(318996507/125000000000:ℝ)) (C:=(265307913287/1000000000000:ℝ)) (L:=(46261683/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n191379 N d hb hSeed) (n191871 N d hb hSeed) (n188158 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n191876 : subboxTail N d hb 8 ![12,14,14]≤(4165704187/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=8) (P:=(1008331263799/1000000000000:ℝ)) (E:=(4165704187/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n191872 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n192117 : subboxTail N d hb 12 ![12,14,14]≤(268863991/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=8) (t:=12) (Y:=(4165704187/1000000000000:ℝ)) (B:=(268863991/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n191876 N d hb hSeed) (by norm_num)

private theorem n192118 : subboxRatio N d hb 7 ![12,14,16]≤(101908634981/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(507010722903/500000000000:ℝ)) (P:=(101908634981/100000000000:ℝ)) (Y:=(268863991/1000000000000:ℝ)) (E:=(4165704187/1000000000000:ℝ)) (C:=(64542266789/1000000000000:ℝ)) (L:=(17353091/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n191370 N d hb hSeed) (n192117 N d hb hSeed) (n191876 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n192121 : subboxTail N d hb 7 ![12,14,16]≤(4772022091/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=7) (P:=(101908634981/100000000000:ℝ)) (E:=(4772022091/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n192118 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n192130 : subboxTail N d hb 12 ![12,14,16]≤(172049807/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=7) (t:=12) (Y:=(4772022091/500000000000:ℝ)) (B:=(172049807/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n192121 N d hb hSeed) (by norm_num)

private theorem n192131 : subboxRatio N d hb 8 ![12,14,16]≤(504801628931/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1006865584437/1000000000000:ℝ)) (P:=(504801628931/500000000000:ℝ)) (Y:=(172049807/500000000000:ℝ)) (E:=(4772022091/500000000000:ℝ)) (C:=(70074723927/1000000000000:ℝ)) (L:=(4822537/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n191379 N d hb hSeed) (n192130 N d hb hSeed) (n192121 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n192134 : subboxTail N d hb 8 ![12,14,16]≤(4801739641/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(504801628931/500000000000:ℝ)) (E:=(4801739641/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n192131 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n192254 : subboxRatio N d hb 8 ![14,14,14]≤(252537354991/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1008331263799/1000000000000:ℝ)) (P:=(252537354991/250000000000:ℝ)) (Y:=(94370723/200000000000:ℝ)) (E:=(6060914967/1000000000000:ℝ)) (C:=(279019494659/1000000000000:ℝ)) (L:=(131656357/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n191872 N d hb hSeed) (n188708 N d hb hSeed) (n188579 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n192260 : subboxTail N d hb 8 ![14,14,14]≤(5074840677/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=8) (P:=(252537354991/250000000000:ℝ)) (E:=(5074840677/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n192254 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n192508 : subboxTail N d hb 12 ![14,14,14]≤(180760537/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=8) (t:=12) (Y:=(5074840677/1000000000000:ℝ)) (B:=(180760537/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n192260 N d hb hSeed) (by norm_num)

private theorem n192509 : subboxRatio N d hb 7 ![14,14,16]≤(1022712301219/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(101663842433/100000000000:ℝ)) (P:=(1022712301219/1000000000000:ℝ)) (Y:=(180760537/500000000000:ℝ)) (E:=(5074840677/1000000000000:ℝ)) (C:=(17809479007/250000000000:ℝ)) (L:=(25754007/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n191861 N d hb hSeed) (n192508 N d hb hSeed) (n192260 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n192512 : subboxTail N d hb 7 ![14,14,16]≤(5678807751/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(1022712301219/1000000000000:ℝ)) (E:=(5678807751/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n192509 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n192522 : subboxTail N d hb 12 ![14,14,16]≤(231833701/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=12) (Y:=(5678807751/500000000000:ℝ)) (B:=(231833701/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n192512 N d hb hSeed) (by norm_num)

private theorem n192523 : subboxRatio N d hb 8 ![14,14,16]≤(1011712588431/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1008331263799/1000000000000:ℝ)) (P:=(1011712588431/1000000000000:ℝ)) (Y:=(231833701/500000000000:ℝ)) (E:=(5678807751/500000000000:ℝ)) (C:=(77399030643/1000000000000:ℝ)) (L:=(35887407/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n191872 N d hb hSeed) (n192522 N d hb hSeed) (n192512 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n192526 : subboxTail N d hb 8 ![14,14,16]≤(2928247539/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1011712588431/1000000000000:ℝ)) (E:=(2928247539/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n192523 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n192659 : subboxRatio N d hb 8 ![14,16,16]≤(1013543647257/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1011712588431/1000000000000:ℝ)) (P:=(1013543647257/1000000000000:ℝ)) (Y:=(169566403/1000000000000:ℝ)) (E:=(700385317/100000000000:ℝ)) (C:=(14464527869/50000000000:ℝ)) (L:=(49053959/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n192523 N d hb hSeed) (n188855 N d hb hSeed) (n188728 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n192664 : subboxTail N d hb 8 ![14,16,16]≤(6772134197/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1013543647257/1000000000000:ℝ)) (E:=(6772134197/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n192659 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n192677 : subboxTail N d hb 13 ![14,16,16]≤(298489479/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=13) (Y:=(6772134197/1000000000000:ℝ)) (B:=(298489479/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n192664 N d hb hSeed) (by norm_num)

private theorem n192794 : subboxTail N d hb 14 ![16,16,16]≤(109297513/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(1619555617/200000000000:ℝ)) (B:=(109297513/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n188881 N d hb hSeed) (by norm_num)

private theorem n192795 : subboxRatio N d hb 8 ![16,16,16]≤(1015680465541/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1013543647257/1000000000000:ℝ)) (P:=(1015680465541/1000000000000:ℝ)) (Y:=(109297513/500000000000:ℝ)) (E:=(1619555617/200000000000:ℝ)) (C:=(29997942491/100000000000:ℝ)) (L:=(6557401/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n192659 N d hb hSeed) (n192794 N d hb hSeed) (n188881 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n192803 : subboxTail N d hb 8 ![16,16,16]≤(7840714763/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1015680465541/1000000000000:ℝ)) (E:=(7840714763/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n192795 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n192936 : subboxTail N d hb 8 ![8,8,10]≤(12998567/25000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(8860784357/1000000000000:ℝ)) (B:=(12998567/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n189017 N d hb hSeed) (by norm_num)

private theorem n192937 : subboxRatio N d hb 5 ![8,8,10]≤(508859336643/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(126710829867/125000000000:ℝ)) (P:=(508859336643/500000000000:ℝ)) (Y:=(12998567/25000000000:ℝ)) (E:=(8860784357/1000000000000:ℝ)) (C:=(151004144547/1000000000000:ℝ)) (L:=(78513499/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n184764 N d hb hSeed) (n192936 N d hb hSeed) (n189017 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n192939 : subboxTail N d hb 5 ![8,8,10]≤(8860032103/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(508859336643/500000000000:ℝ)) (E:=(8860032103/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n192937 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n192944 : subboxTail N d hb 7 ![8,8,10]≤(1337856133/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=7) (Y:=(8860032103/1000000000000:ℝ)) (B:=(1337856133/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n192939 N d hb hSeed) (by norm_num)

private theorem n193097 : subboxTail N d hb 8 ![8,10,10]≤(793896019/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(1442986533/125000000000:ℝ)) (B:=(793896019/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n189194 N d hb hSeed) (by norm_num)

private theorem n193098 : subboxRatio N d hb 5 ![8,10,10]≤(255768835717/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(508859336643/500000000000:ℝ)) (P:=(255768835717/250000000000:ℝ)) (Y:=(793896019/1000000000000:ℝ)) (E:=(1442986533/125000000000:ℝ)) (C:=(10491097507/62500000000:ℝ)) (L:=(16657681/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n192937 N d hb hSeed) (n193097 N d hb hSeed) (n189194 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n193101 : subboxTail N d hb 5 ![8,10,10]≤(5769603857/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(255768835717/250000000000:ℝ)) (E:=(5769603857/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n193098 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n193356 : subboxTail N d hb 8 ![10,10,10]≤(19175989/15625000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(3031210431/200000000000:ℝ)) (B:=(19175989/15625000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n189481 N d hb hSeed) (by norm_num)

private theorem n193357 : subboxRatio N d hb 5 ![10,10,10]≤(1030268940553/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(255768835717/250000000000:ℝ)) (P:=(1030268940553/1000000000000:ℝ)) (Y:=(19175989/15625000000:ℝ)) (E:=(3031210431/200000000000:ℝ)) (C:=(93584611299/500000000000:ℝ)) (L:=(229705917/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n193098 N d hb hSeed) (n193356 N d hb hSeed) (n189481 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n193361 : subboxTail N d hb 5 ![10,10,10]≤(302758769/20000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1030268940553/1000000000000:ℝ)) (E:=(302758769/20000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n193357 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n193362 : subboxTail N d hb 6 ![10,10,10]≤(3273784487/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(302758769/20000000000:ℝ)) (B:=(3273784487/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n193361 N d hb hSeed) (by norm_num)

private theorem n193363 : subboxRatio N d hb 6 ![10,10,10]≤(31660562769/31250000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(3273784487/500000000000:ℝ)) (P:=(31660562769/31250000000:ℝ)) (n193362 N d hb hSeed) (by norm_num)

private theorem n193738 : subboxTail N d hb 10 ![10,10,12]≤(324936039/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(252306681/31250000000:ℝ)) (B:=(324936039/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n189894 N d hb hSeed) (by norm_num)

private theorem n193739 : subboxRatio N d hb 6 ![10,10,12]≤(508058052791/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(31660562769/31250000000:ℝ)) (P:=(508058052791/500000000000:ℝ)) (Y:=(324936039/1000000000000:ℝ)) (E:=(252306681/31250000000:ℝ)) (C:=(200613232847/1000000000000:ℝ)) (L:=(65186469/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n193363 N d hb hSeed) (n193738 N d hb hSeed) (n189894 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n193741 : subboxTail N d hb 6 ![10,10,12]≤(8058576087/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(508058052791/500000000000:ℝ)) (E:=(8058576087/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n193739 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n193747 : subboxTail N d hb 8 ![10,10,12]≤(1615639321/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=8) (Y:=(8058576087/1000000000000:ℝ)) (B:=(1615639321/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n193741 N d hb hSeed) (by norm_num)

private theorem n193748 : subboxRatio N d hb 8 ![10,10,12]≤(1003233888933/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(1615639321/1000000000000:ℝ)) (P:=(1003233888933/1000000000000:ℝ)) (n193747 N d hb hSeed) (by norm_num)

private theorem n194043 : subboxTail N d hb 12 ![10,10,16]≤(105497939/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(558173643/250000000000:ℝ)) (B:=(105497939/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n190669 N d hb hSeed) (by norm_num)

private theorem n194044 : subboxRatio N d hb 8 ![10,10,14]≤(250968602857/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,10,12]) (b:=![10,10,14]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1003233888933/1000000000000:ℝ)) (P:=(250968602857/250000000000:ℝ)) (Y:=(105497939/1000000000000:ℝ)) (E:=(558173643/250000000000:ℝ)) (C:=(6792933313/31250000000:ℝ)) (L:=(11466247/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n193748 N d hb hSeed) (n194043 N d hb hSeed) (n190669 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n194046 : subboxTail N d hb 8 ![10,10,14]≤(242151623/125000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=8) (P:=(250968602857/250000000000:ℝ)) (E:=(242151623/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n194044 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n194134 : subboxTail N d hb 10 ![10,12,12]≤(91920703/200000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(4970499207/500000000000:ℝ)) (B:=(91920703/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n190326 N d hb hSeed) (by norm_num)

private theorem n194135 : subboxRatio N d hb 6 ![10,12,12]≤(1019831811159/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(508058052791/500000000000:ℝ)) (P:=(1019831811159/1000000000000:ℝ)) (Y:=(91920703/200000000000:ℝ)) (E:=(4970499207/500000000000:ℝ)) (C:=(215018916203/1000000000000:ℝ)) (L:=(98823449/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n193739 N d hb hSeed) (n194134 N d hb hSeed) (n190326 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n194139 : subboxTail N d hb 6 ![10,12,12]≤(1983376151/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1019831811159/1000000000000:ℝ)) (E:=(1983376151/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n194135 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n194457 : subboxRatio N d hb 8 ![10,10,16]≤(1004450440393/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1003233888933/1000000000000:ℝ)) (P:=(1004450440393/1000000000000:ℝ)) (Y:=(105497939/1000000000000:ℝ)) (E:=(558173643/250000000000:ℝ)) (C:=(47251397627/1000000000000:ℝ)) (L:=(199397/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n193748 N d hb hSeed) (n194043 N d hb hSeed) (n190669 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n194460 : subboxTail N d hb 8 ![10,10,16]≤(139076951/62500000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(1004450440393/1000000000000:ℝ)) (E:=(139076951/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n194457 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n194656 : subboxRatio N d hb 6 ![12,12,12]≤(1024494352069/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1019831811159/1000000000000:ℝ)) (P:=(1024494352069/1000000000000:ℝ)) (Y:=(654276619/1000000000000:ℝ)) (E:=(122873107/10000000000:ℝ)) (C:=(230755616481/1000000000000:ℝ)) (L:=(37744501/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n194135 N d hb hSeed) (n191354 N d hb hSeed) (n190889 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n194662 : subboxTail N d hb 6 ![12,12,12]≤(12249013581/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1024494352069/1000000000000:ℝ)) (E:=(12249013581/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n194656 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n194669 : subboxTail N d hb 8 ![12,12,12]≤(564717809/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(12249013581/1000000000000:ℝ)) (B:=(564717809/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n194662 N d hb hSeed) (by norm_num)

private theorem n194670 : subboxRatio N d hb 8 ![12,12,12]≤(502827575373/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(564717809/200000000000:ℝ)) (P:=(502827575373/500000000000:ℝ)) (n194669 N d hb hSeed) (by norm_num)

private theorem n195115 : subboxTail N d hb 12 ![12,12,16]≤(248586577/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(3953530699/1000000000000:ℝ)) (B:=(248586577/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n191750 N d hb hSeed) (by norm_num)

private theorem n195116 : subboxRatio N d hb 8 ![12,12,14]≤(125853744839/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(502827575373/500000000000:ℝ)) (P:=(125853744839/125000000000:ℝ)) (Y:=(248586577/1000000000000:ℝ)) (E:=(3953530699/1000000000000:ℝ)) (C:=(125376540933/500000000000:ℝ)) (L:=(1246677/20000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n194670 N d hb hSeed) (n195115 N d hb hSeed) (n191750 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n195467 : subboxRatio N d hb 8 ![12,12,16]≤(201573101943/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(502827575373/500000000000:ℝ)) (P:=(201573101943/200000000000:ℝ)) (Y:=(248586577/1000000000000:ℝ)) (E:=(3953530699/1000000000000:ℝ)) (C:=(31438554033/500000000000:ℝ)) (L:=(3126081/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n194670 N d hb hSeed) (n195115 N d hb hSeed) (n191750 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n195470 : subboxTail N d hb 8 ![12,12,16]≤(1966407843/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(201573101943/200000000000:ℝ)) (E:=(1966407843/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n195467 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n195579 : subboxTail N d hb 12 ![12,14,16]≤(332734561/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(4801739641/1000000000000:ℝ)) (B:=(332734561/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n192134 N d hb hSeed) (by norm_num)

private theorem n195580 : subboxRatio N d hb 8 ![12,14,14]≤(1008275794519/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(125853744839/125000000000:ℝ)) (P:=(1008275794519/1000000000000:ℝ)) (Y:=(332734561/1000000000000:ℝ)) (E:=(4801739641/1000000000000:ℝ)) (C:=(10529545943/40000000000:ℝ)) (L:=(21897149/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n195116 N d hb hSeed) (n195579 N d hb hSeed) (n192134 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n195825 : subboxRatio N d hb 8 ![12,14,16]≤(1009541401139/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(125853744839/125000000000:ℝ)) (P:=(1009541401139/1000000000000:ℝ)) (Y:=(332734561/1000000000000:ℝ)) (E:=(4801739641/1000000000000:ℝ)) (C:=(8661823263/125000000000:ℝ)) (L:=(23056703/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n195116 N d hb hSeed) (n195579 N d hb hSeed) (n192134 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n195828 : subboxTail N d hb 8 ![12,14,16]≤(2385404577/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(1009541401139/1000000000000:ℝ)) (E:=(2385404577/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n195825 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n196194 : subboxTail N d hb 12 ![14,14,16]≤(448184337/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(2928247539/500000000000:ℝ)) (B:=(448184337/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n192526 N d hb hSeed) (by norm_num)

private theorem n196195 : subboxRatio N d hb 8 ![14,14,16]≤(1011619114717/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1008275794519/1000000000000:ℝ)) (P:=(1011619114717/1000000000000:ℝ)) (Y:=(448184337/1000000000000:ℝ)) (E:=(2928247539/500000000000:ℝ)) (C:=(15305548149/200000000000:ℝ)) (L:=(17149267/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n195580 N d hb hSeed) (n196194 N d hb hSeed) (n192526 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n196198 : subboxTail N d hb 8 ![14,14,16]≤(116195069/20000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1011619114717/1000000000000:ℝ)) (E:=(116195069/20000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n196195 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n196327 : subboxTail N d hb 14 ![14,16,16]≤(39967753/250000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(6772134197/1000000000000:ℝ)) (B:=(39967753/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n192664 N d hb hSeed) (by norm_num)

private theorem n196328 : subboxRatio N d hb 8 ![14,16,16]≤(202685726993/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=13) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1011619114717/1000000000000:ℝ)) (P:=(202685726993/200000000000:ℝ)) (Y:=(39967753/250000000000:ℝ)) (E:=(298489479/1000000000000:ℝ)) (C:=(143433764421/500000000000:ℝ)) (L:=(22930901/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n196195 N d hb hSeed) (n196327 N d hb hSeed) (n192677 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n196333 : subboxTail N d hb 8 ![14,16,16]≤(3357310103/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(202685726993/200000000000:ℝ)) (E:=(3357310103/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n196328 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n196343 : subboxTail N d hb 12 ![14,16,16]≤(17194209/31250000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=12) (Y:=(3357310103/500000000000:ℝ)) (B:=(17194209/31250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n196333 N d hb hSeed) (by norm_num)

private theorem n196459 : subboxTail N d hb 14 ![16,16,16]≤(25824529/125000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(7840714763/1000000000000:ℝ)) (B:=(25824529/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n192803 N d hb hSeed) (by norm_num)

private theorem n196460 : subboxRatio N d hb 8 ![16,16,16]≤(507769492199/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(202685726993/200000000000:ℝ)) (P:=(507769492199/500000000000:ℝ)) (Y:=(25824529/125000000000:ℝ)) (E:=(7840714763/1000000000000:ℝ)) (C:=(59513968321/200000000000:ℝ)) (L:=(7684601/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n196328 N d hb hSeed) (n196459 N d hb hSeed) (n192803 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n196468 : subboxTail N d hb 8 ![16,16,16]≤(3884980631/500000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(507769492199/500000000000:ℝ)) (E:=(3884980631/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n196460 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n196601 : subboxTail N d hb 8 ![8,8,10]≤(103974411/200000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(8860032103/1000000000000:ℝ)) (B:=(103974411/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n192939 N d hb hSeed) (by norm_num)

private theorem n196602 : subboxRatio N d hb 5 ![8,8,10]≤(254429649263/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=7) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(126710829867/125000000000:ℝ)) (P:=(254429649263/250000000000:ℝ)) (Y:=(103974411/200000000000:ℝ)) (E:=(1337856133/1000000000000:ℝ)) (C:=(30199803297/200000000000:ℝ)) (L:=(78500169/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n184764 N d hb hSeed) (n196601 N d hb hSeed) (n192944 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n196604 : subboxTail N d hb 5 ![8,8,10]≤(8859993977/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(254429649263/250000000000:ℝ)) (E:=(8859993977/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n196602 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n196756 : subboxTail N d hb 8 ![8,10,10]≤(793380617/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(5769603857/500000000000:ℝ)) (B:=(793380617/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n193101 N d hb hSeed) (by norm_num)

private theorem n196757 : subboxRatio N d hb 5 ![8,10,10]≤(255768674773/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(254429649263/250000000000:ℝ)) (P:=(255768674773/250000000000:ℝ)) (Y:=(793380617/1000000000000:ℝ)) (E:=(5769603857/500000000000:ℝ)) (C:=(41957577493/250000000000:ℝ)) (L:=(66576657/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n196602 N d hb hSeed) (n196756 N d hb hSeed) (n193101 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n196760 : subboxTail N d hb 5 ![8,10,10]≤(11538885697/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(255768674773/250000000000:ℝ)) (E:=(11538885697/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n196757 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n197000 : subboxTail N d hb 8 ![10,10,10]≤(612458661/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(302758769/20000000000:ℝ)) (B:=(612458661/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n193361 N d hb hSeed) (by norm_num)

private theorem n197001 : subboxRatio N d hb 5 ![10,10,10]≤(515132838933/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(255768674773/250000000000:ℝ)) (P:=(515132838933/500000000000:ℝ)) (Y:=(612458661/500000000000:ℝ)) (E:=(302758769/20000000000:ℝ)) (C:=(18707971261/100000000000:ℝ)) (L:=(11457859/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n196757 N d hb hSeed) (n197000 N d hb hSeed) (n193361 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n197005 : subboxTail N d hb 5 ![10,10,10]≤(236504781/15625000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(515132838933/500000000000:ℝ)) (E:=(236504781/15625000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n197001 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n197006 : subboxTail N d hb 6 ![10,10,10]≤(6546721681/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(236504781/15625000000:ℝ)) (B:=(6546721681/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n197005 N d hb hSeed) (by norm_num)

private theorem n197007 : subboxRatio N d hb 6 ![10,10,10]≤(1013136302927/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(6546721681/1000000000000:ℝ)) (P:=(1013136302927/1000000000000:ℝ)) (n197006 N d hb hSeed) (by norm_num)

private theorem n197012 : subboxTail N d hb 7 ![10,10,10]≤(1415786811/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(236504781/15625000000:ℝ)) (B:=(1415786811/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n197005 N d hb hSeed) (by norm_num)

private theorem n197013 : subboxRatio N d hb 7 ![10,10,10]≤(502835582527/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(1415786811/500000000000:ℝ)) (P:=(502835582527/500000000000:ℝ)) (n197012 N d hb hSeed) (by norm_num)

private theorem n197363 : subboxTail N d hb 10 ![10,10,12]≤(80978649/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(8058576087/1000000000000:ℝ)) (B:=(80978649/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n193741 N d hb hSeed) (by norm_num)

private theorem n197364 : subboxRatio N d hb 6 ![10,10,12]≤(254028264359/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1013136302927/1000000000000:ℝ)) (P:=(254028264359/250000000000:ℝ)) (Y:=(80978649/250000000000:ℝ)) (E:=(8058576087/1000000000000:ℝ)) (C:=(25060868449/125000000000:ℝ)) (L:=(8117581/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n197007 N d hb hSeed) (n197363 N d hb hSeed) (n193741 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n197368 : subboxTail N d hb 10 ![10,10,14]≤(406416859/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=10) (Y:=(242151623/125000000000:ℝ)) (B:=(406416859/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n194046 N d hb hSeed) (by norm_num)

private theorem n197369 : subboxRatio N d hb 7 ![10,10,12]≤(251803603389/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(502835582527/500000000000:ℝ)) (P:=(251803603389/250000000000:ℝ)) (Y:=(406416859/1000000000000:ℝ)) (E:=(242151623/125000000000:ℝ)) (C:=(26224327317/125000000000:ℝ)) (L:=(85264069/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n197013 N d hb hSeed) (n197368 N d hb hSeed) (n194046 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n197371 : subboxTail N d hb 7 ![10,10,12]≤(901813429/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=7) (P:=(251803603389/250000000000:ℝ)) (E:=(901813429/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n197369 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n197372 : subboxTail N d hb 8 ![10,10,12]≤(1615109349/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=8) (Y:=(901813429/250000000000:ℝ)) (B:=(1615109349/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n197371 N d hb hSeed) (by norm_num)

private theorem n197373 : subboxRatio N d hb 8 ![10,10,12]≤(1003232827277/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(1615109349/1000000000000:ℝ)) (P:=(1003232827277/1000000000000:ℝ)) (n197372 N d hb hSeed) (by norm_num)

private theorem n197376 : subboxTail N d hb 9 ![10,10,12]≤(180786993/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=9) (Y:=(901813429/250000000000:ℝ)) (B:=(180786993/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n197371 N d hb hSeed) (by norm_num)

private theorem n197654 : subboxTail N d hb 12 ![10,10,16]≤(104969401/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(139076951/62500000000:ℝ)) (B:=(104969401/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n194460 N d hb hSeed) (by norm_num)

private theorem n197655 : subboxRatio N d hb 8 ![10,10,14]≤(501936343793/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,10,12]) (b:=![10,10,14]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1003232827277/1000000000000:ℝ)) (P:=(501936343793/500000000000:ℝ)) (Y:=(104969401/1000000000000:ℝ)) (E:=(139076951/62500000000:ℝ)) (C:=(217191981557/1000000000000:ℝ)) (L:=(1424907/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n197373 N d hb hSeed) (n197654 N d hb hSeed) (n194460 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n197657 : subboxTail N d hb 8 ![10,10,14]≤(968175527/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=8) (P:=(501936343793/500000000000:ℝ)) (E:=(968175527/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n197655 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n197658 : subboxTail N d hb 9 ![10,10,14]≤(110858021/125000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=9) (Y:=(968175527/500000000000:ℝ)) (B:=(110858021/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n197657 N d hb hSeed) (by norm_num)

private theorem n197740 : subboxTail N d hb 10 ![10,12,12]≤(457746627/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(1983376151/200000000000:ℝ)) (B:=(457746627/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n194139 N d hb hSeed) (by norm_num)

private theorem n197741 : subboxRatio N d hb 6 ![10,12,12]≤(509913178489/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(254028264359/250000000000:ℝ)) (P:=(509913178489/500000000000:ℝ)) (Y:=(457746627/1000000000000:ℝ)) (E:=(1983376151/200000000000:ℝ)) (C:=(214844891099/1000000000000:ℝ)) (L:=(24586131/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n197364 N d hb hSeed) (n197740 N d hb hSeed) (n194139 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n197745 : subboxTail N d hb 6 ![10,12,12]≤(495707643/50000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(509913178489/500000000000:ℝ)) (E:=(495707643/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n197741 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n197746 : subboxTail N d hb 7 ![10,12,12]≤(4595134339/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=7) (Y:=(495707643/50000000000:ℝ)) (B:=(4595134339/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n197745 N d hb hSeed) (by norm_num)

private theorem n198050 : subboxRatio N d hb 8 ![10,10,16]≤(125556043597/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1003232827277/1000000000000:ℝ)) (P:=(125556043597/125000000000:ℝ)) (Y:=(104969401/1000000000000:ℝ)) (E:=(139076951/62500000000:ℝ)) (C:=(47172356853/1000000000000:ℝ)) (L:=(2475827/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n197373 N d hb hSeed) (n197654 N d hb hSeed) (n194460 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n198053 : subboxTail N d hb 8 ![10,10,16]≤(2224185391/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(125556043597/125000000000:ℝ)) (E:=(2224185391/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n198050 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n198238 : subboxTail N d hb 10 ![12,12,12]≤(650881399/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(12249013581/1000000000000:ℝ)) (B:=(650881399/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n194662 N d hb hSeed) (by norm_num)

private theorem n198239 : subboxRatio N d hb 6 ![12,12,12]≤(1024484568363/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(509913178489/500000000000:ℝ)) (P:=(1024484568363/1000000000000:ℝ)) (Y:=(650881399/1000000000000:ℝ)) (E:=(12249013581/1000000000000:ℝ)) (C:=(28814453369/125000000000:ℝ)) (L:=(150038333/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n197741 N d hb hSeed) (n198238 N d hb hSeed) (n194662 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n198245 : subboxTail N d hb 6 ![12,12,12]≤(6122059763/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1024484568363/1000000000000:ℝ)) (E:=(6122059763/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n198239 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n198252 : subboxTail N d hb 8 ![12,12,12]≤(2822084937/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(6122059763/500000000000:ℝ)) (B:=(2822084937/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n198245 N d hb hSeed) (by norm_num)

private theorem n198253 : subboxRatio N d hb 8 ![12,12,12]≤(502826067019/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(2822084937/1000000000000:ℝ)) (P:=(502826067019/500000000000:ℝ)) (n198252 N d hb hSeed) (by norm_num)

private theorem n198677 : subboxTail N d hb 12 ![12,12,16]≤(61658847/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(1966407843/500000000000:ℝ)) (B:=(61658847/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n195470 N d hb hSeed) (by norm_num)

private theorem n198678 : subboxRatio N d hb 8 ![12,12,14]≤(1006824718047/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(502826067019/500000000000:ℝ)) (P:=(1006824718047/1000000000000:ℝ)) (Y:=(61658847/250000000000:ℝ)) (E:=(1966407843/500000000000:ℝ)) (C:=(50084794281/200000000000:ℝ)) (L:=(61763413/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n198253 N d hb hSeed) (n198677 N d hb hSeed) (n195470 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n199016 : subboxRatio N d hb 8 ![12,12,16]≤(1007859021861/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(502826067019/500000000000:ℝ)) (P:=(1007859021861/1000000000000:ℝ)) (Y:=(61658847/250000000000:ℝ)) (E:=(1966407843/500000000000:ℝ)) (C:=(31356082727/500000000000:ℝ)) (L:=(15467039/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n198253 N d hb hSeed) (n198677 N d hb hSeed) (n195470 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n199019 : subboxTail N d hb 8 ![12,12,16]≤(3929571609/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1007859021861/1000000000000:ℝ)) (E:=(3929571609/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n199016 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n199125 : subboxTail N d hb 12 ![12,14,16]≤(329524771/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(2385404577/500000000000:ℝ)) (B:=(329524771/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n195828 N d hb hSeed) (by norm_num)

private theorem n199126 : subboxRatio N d hb 8 ![12,14,14]≤(63016680637/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1006824718047/1000000000000:ℝ)) (P:=(63016680637/62500000000:ℝ)) (Y:=(329524771/1000000000000:ℝ)) (E:=(2385404577/500000000000:ℝ)) (C:=(52562741337/200000000000:ℝ)) (L:=(43301813/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n198678 N d hb hSeed) (n199125 N d hb hSeed) (n195828 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n199361 : subboxRatio N d hb 8 ![12,14,16]≤(1009530374587/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1006824718047/1000000000000:ℝ)) (P:=(1009530374587/1000000000000:ℝ)) (Y:=(329524771/1000000000000:ℝ)) (E:=(2385404577/500000000000:ℝ)) (C:=(69071044421/1000000000000:ℝ)) (L:=(1138031/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n198678 N d hb hSeed) (n199125 N d hb hSeed) (n195828 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n199364 : subboxTail N d hb 8 ![12,14,16]≤(2382647751/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(1009530374587/1000000000000:ℝ)) (E:=(2382647751/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n199361 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n199723 : subboxTail N d hb 12 ![14,14,16]≤(44282951/100000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(116195069/20000000000:ℝ)) (B:=(44282951/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n196198 N d hb hSeed) (by norm_num)

private theorem n199724 : subboxRatio N d hb 8 ![14,14,16]≤(1011600535137/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(63016680637/62500000000:ℝ)) (P:=(1011600535137/1000000000000:ℝ)) (Y:=(44282951/100000000000:ℝ)) (E:=(116195069/20000000000:ℝ)) (C:=(9527717351/125000000000:ℝ)) (L:=(6750647/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n199126 N d hb hSeed) (n199723 N d hb hSeed) (n196198 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n199727 : subboxTail N d hb 8 ![14,14,16]≤(5800462721/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1011600535137/1000000000000:ℝ)) (E:=(5800462721/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n199724 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n199850 : subboxTail N d hb 14 ![14,16,16]≤(78751267/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(3357310103/500000000000:ℝ)) (B:=(78751267/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n196333 N d hb hSeed) (by norm_num)

private theorem n199851 : subboxRatio N d hb 8 ![14,16,16]≤(6333783791/6250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=12) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1011600535137/1000000000000:ℝ)) (P:=(6333783791/6250000000:ℝ)) (Y:=(78751267/500000000000:ℝ)) (E:=(17194209/31250000000:ℝ)) (C:=(35782063219/125000000000:ℝ)) (L:=(360689/8000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n199724 N d hb hSeed) (n199850 N d hb hSeed) (n196343 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n199856 : subboxTail N d hb 8 ![14,16,16]≤(1340600887/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(6333783791/6250000000:ℝ)) (E:=(1340600887/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n199851 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n199978 : subboxTail N d hb 14 ![16,16,16]≤(50836191/250000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(3884980631/500000000000:ℝ)) (B:=(50836191/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n196468 N d hb hSeed) (by norm_num)

private theorem n199979 : subboxRatio N d hb 8 ![16,16,16]≤(507754865579/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(6333783791/6250000000:ℝ)) (P:=(507754865579/500000000000:ℝ)) (Y:=(50836191/250000000000:ℝ)) (E:=(3884980631/500000000000:ℝ)) (C:=(37112031361/125000000000:ℝ)) (L:=(30186149/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n199851 N d hb hSeed) (n199978 N d hb hSeed) (n196468 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n199987 : subboxTail N d hb 8 ![16,16,16]≤(7755331997/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(507754865579/500000000000:ℝ)) (E:=(7755331997/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n199979 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n200120 : subboxTail N d hb 8 ![8,8,10]≤(129967119/250000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(8859993977/1000000000000:ℝ)) (B:=(129967119/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n196604 N d hb hSeed) (by norm_num)

private theorem n200121 : subboxRatio N d hb 5 ![8,8,10]≤(1017718593189/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(126710829867/125000000000:ℝ)) (P:=(1017718593189/1000000000000:ℝ)) (Y:=(129967119/250000000000:ℝ)) (E:=(8859993977/1000000000000:ℝ)) (C:=(150998756597/1000000000000:ℝ)) (L:=(78499493/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n184764 N d hb hSeed) (n200120 N d hb hSeed) (n196604 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n200123 : subboxTail N d hb 5 ![8,8,10]≤(1771998409/200000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1017718593189/1000000000000:ℝ)) (E:=(1771998409/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n200121 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n200262 : subboxTail N d hb 8 ![8,10,10]≤(99168149/125000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(11538885697/1000000000000:ℝ)) (B:=(99168149/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n196760 N d hb hSeed) (by norm_num)

private theorem n200263 : subboxRatio N d hb 5 ![8,10,10]≤(255768664143/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1017718593189/1000000000000:ℝ)) (P:=(255768664143/250000000000:ℝ)) (Y:=(99168149/125000000000:ℝ)) (E:=(11538885697/1000000000000:ℝ)) (C:=(4195710911/25000000000:ℝ)) (L:=(133145883/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n200121 N d hb hSeed) (n200262 N d hb hSeed) (n196760 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n200266 : subboxTail N d hb 5 ![8,10,10]≤(11538864429/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(255768664143/250000000000:ℝ)) (E:=(11538864429/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n200263 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n200491 : subboxTail N d hb 8 ![10,10,10]≤(612352989/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(236504781/15625000000:ℝ)) (B:=(612352989/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n197005 N d hb hSeed) (by norm_num)

private theorem n200492 : subboxRatio N d hb 5 ![10,10,10]≤(515132701703/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(255768664143/250000000000:ℝ)) (P:=(515132701703/500000000000:ℝ)) (Y:=(612352989/500000000000:ℝ)) (E:=(236504781/15625000000:ℝ)) (C:=(93535821267/500000000000:ℝ)) (L:=(114553879/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n200263 N d hb hSeed) (n200491 N d hb hSeed) (n197005 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n200496 : subboxTail N d hb 5 ![10,10,10]≤(756808433/50000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(515132701703/500000000000:ℝ)) (E:=(756808433/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n200492 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n200497 : subboxTail N d hb 6 ![10,10,10]≤(6546650407/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(756808433/50000000000:ℝ)) (B:=(6546650407/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n200496 N d hb hSeed) (by norm_num)

private theorem n200498 : subboxRatio N d hb 6 ![10,10,10]≤(506568079723/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(6546650407/1000000000000:ℝ)) (P:=(506568079723/500000000000:ℝ)) (n200497 N d hb hSeed) (by norm_num)

private theorem n200503 : subboxTail N d hb 7 ![10,10,10]≤(2831537657/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(756808433/50000000000:ℝ)) (B:=(2831537657/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n200496 N d hb hSeed) (by norm_num)

private theorem n200504 : subboxRatio N d hb 7 ![10,10,10]≤(25141777323/25000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(2831537657/1000000000000:ℝ)) (P:=(25141777323/25000000000:ℝ)) (n200503 N d hb hSeed) (by norm_num)

private theorem n200842 : subboxTail N d hb 10 ![10,10,12]≤(161890893/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=10) (Y:=(901813429/250000000000:ℝ)) (B:=(161890893/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n197371 N d hb hSeed) (by norm_num)

private theorem n200843 : subboxRatio N d hb 6 ![10,10,12]≤(7938380901/7812500000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=9) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(506568079723/500000000000:ℝ)) (P:=(7938380901/7812500000:ℝ)) (Y:=(161890893/500000000000:ℝ)) (E:=(180786993/250000000000:ℝ)) (C:=(100235252283/500000000000:ℝ)) (L:=(32454349/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n200498 N d hb hSeed) (n200842 N d hb hSeed) (n197376 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n200846 : subboxTail N d hb 10 ![10,10,14]≤(101547709/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=10) (Y:=(968175527/500000000000:ℝ)) (B:=(101547709/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n197657 N d hb hSeed) (by norm_num)

private theorem n200847 : subboxRatio N d hb 7 ![10,10,12]≤(1007214111093/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=9) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(25141777323/25000000000:ℝ)) (P:=(1007214111093/1000000000000:ℝ)) (Y:=(101547709/250000000000:ℝ)) (E:=(110858021/125000000000:ℝ)) (C:=(104885639317/500000000000:ℝ)) (L:=(85207171/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n200504 N d hb hSeed) (n200846 N d hb hSeed) (n197658 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n200849 : subboxTail N d hb 7 ![10,10,12]≤(3607102479/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=7) (P:=(1007214111093/1000000000000:ℝ)) (E:=(3607102479/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n200847 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n200850 : subboxTail N d hb 8 ![10,10,12]≤(1615031961/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=8) (Y:=(3607102479/1000000000000:ℝ)) (B:=(1615031961/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n200849 N d hb hSeed) (by norm_num)

private theorem n200851 : subboxRatio N d hb 8 ![10,10,12]≤(1003232672251/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(1615031961/1000000000000:ℝ)) (P:=(1003232672251/1000000000000:ℝ)) (n200850 N d hb hSeed) (by norm_num)

private theorem n201117 : subboxTail N d hb 12 ![10,10,16]≤(6555963/62500000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(2224185391/1000000000000:ℝ)) (B:=(6555963/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n198053 N d hb hSeed) (by norm_num)

private theorem n201118 : subboxRatio N d hb 8 ![10,10,14]≤(1003872438777/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,10,12]) (b:=![10,10,14]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1003232672251/1000000000000:ℝ)) (P:=(1003872438777/1000000000000:ℝ)) (Y:=(6555963/62500000000:ℝ)) (E:=(2224185391/1000000000000:ℝ)) (C:=(54291614287/250000000000:ℝ)) (L:=(5694941/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n200851 N d hb hSeed) (n201117 N d hb hSeed) (n198053 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n201120 : subboxTail N d hb 8 ![10,10,14]≤(242028331/125000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=8) (P:=(1003872438777/1000000000000:ℝ)) (E:=(242028331/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n201118 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n201199 : subboxTail N d hb 10 ![10,12,12]≤(457536787/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(495707643/50000000000:ℝ)) (B:=(457536787/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n197745 N d hb hSeed) (by norm_num)

private theorem n201200 : subboxRatio N d hb 6 ![10,12,12]≤(203965158321/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(7938380901/7812500000:ℝ)) (P:=(203965158321/200000000000:ℝ)) (Y:=(457536787/1000000000000:ℝ)) (E:=(4595134339/1000000000000:ℝ)) (C:=(107412594783/500000000000:ℝ)) (L:=(98290427/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n200843 N d hb hSeed) (n201199 N d hb hSeed) (n197746 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n201204 : subboxTail N d hb 6 ![10,12,12]≤(991387009/100000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(203965158321/200000000000:ℝ)) (E:=(991387009/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n201200 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n201495 : subboxRatio N d hb 8 ![10,10,16]≤(1004448047413/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1003232672251/1000000000000:ℝ)) (P:=(1004448047413/1000000000000:ℝ)) (Y:=(6555963/62500000000:ℝ)) (E:=(2224185391/1000000000000:ℝ)) (C:=(47161270111/1000000000000:ℝ)) (L:=(4947/1000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n200851 N d hb hSeed) (n201117 N d hb hSeed) (n198053 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n201498 : subboxTail N d hb 8 ![10,10,16]≤(556008677/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(1004448047413/1000000000000:ℝ)) (E:=(556008677/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n201495 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n201673 : subboxTail N d hb 10 ![12,12,12]≤(162612007/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(6122059763/500000000000:ℝ)) (B:=(162612007/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n198245 N d hb hSeed) (by norm_num)

private theorem n201674 : subboxRatio N d hb 6 ![12,12,12]≤(1024483477171/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(203965158321/200000000000:ℝ)) (P:=(1024483477171/1000000000000:ℝ)) (Y:=(162612007/250000000000:ℝ)) (E:=(6122059763/500000000000:ℝ)) (C:=(115242461189/500000000000:ℝ)) (L:=(149918463/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n201200 N d hb hSeed) (n201673 N d hb hSeed) (n198245 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n201680 : subboxTail N d hb 6 ![12,12,12]≤(2448714737/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1024483477171/1000000000000:ℝ)) (E:=(2448714737/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n201674 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n201687 : subboxTail N d hb 8 ![12,12,12]≤(1410958597/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(2448714737/200000000000:ℝ)) (B:=(1410958597/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n201680 N d hb hSeed) (by norm_num)

private theorem n201688 : subboxRatio N d hb 8 ![12,12,12]≤(201130359521/200000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(1410958597/500000000000:ℝ)) (P:=(201130359521/200000000000:ℝ)) (n201687 N d hb hSeed) (by norm_num)

private theorem n202095 : subboxTail N d hb 12 ![12,12,16]≤(123165143/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(3929571609/1000000000000:ℝ)) (B:=(123165143/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n199019 N d hb hSeed) (by norm_num)

private theorem n202096 : subboxRatio N d hb 8 ![12,12,14]≤(1006824056523/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(201130359521/200000000000:ℝ)) (P:=(1006824056523/1000000000000:ℝ)) (Y:=(123165143/500000000000:ℝ)) (E:=(3929571609/1000000000000:ℝ)) (C:=(125186156611/500000000000:ℝ)) (L:=(61674283/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n201688 N d hb hSeed) (n202095 N d hb hSeed) (n199019 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n202416 : subboxRatio N d hb 8 ![12,12,16]≤(1007858188107/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(201130359521/200000000000:ℝ)) (P:=(1007858188107/1000000000000:ℝ)) (Y:=(123165143/500000000000:ℝ)) (E:=(3929571609/1000000000000:ℝ)) (C:=(15671573807/250000000000:ℝ)) (L:=(15441533/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n201688 N d hb hSeed) (n202095 N d hb hSeed) (n199019 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n202419 : subboxTail N d hb 8 ![12,12,16]≤(491144339/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1007858188107/1000000000000:ℝ)) (E:=(491144339/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n202416 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n202522 : subboxTail N d hb 12 ![12,14,16]≤(65790737/200000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(2382647751/500000000000:ℝ)) (B:=(65790737/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n199364 N d hb hSeed) (by norm_num)

private theorem n202523 : subboxRatio N d hb 8 ![12,14,14]≤(504132811133/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1006824056523/1000000000000:ℝ)) (P:=(504132811133/500000000000:ℝ)) (Y:=(65790737/200000000000:ℝ)) (E:=(2382647751/500000000000:ℝ)) (C:=(262737739709/1000000000000:ℝ)) (L:=(86428547/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n202096 N d hb hSeed) (n202522 N d hb hSeed) (n199364 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n202749 : subboxRatio N d hb 8 ![12,14,16]≤(1009528774813/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1006824056523/1000000000000:ℝ)) (P:=(1009528774813/1000000000000:ℝ)) (Y:=(65790737/200000000000:ℝ)) (E:=(2382647751/500000000000:ℝ)) (C:=(69031119867/1000000000000:ℝ)) (L:=(22708041/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n202096 N d hb hSeed) (n202522 N d hb hSeed) (n199364 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n202752 : subboxTail N d hb 8 ![12,14,16]≤(4764495561/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(1009528774813/1000000000000:ℝ)) (E:=(4764495561/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n202749 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n203104 : subboxTail N d hb 12 ![14,14,16]≤(441767701/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(5800462721/1000000000000:ℝ)) (B:=(441767701/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n199727 N d hb hSeed) (by norm_num)

private theorem n203105 : subboxRatio N d hb 8 ![14,14,16]≤(1011597516563/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(504132811133/500000000000:ℝ)) (P:=(1011597516563/1000000000000:ℝ)) (Y:=(441767701/1000000000000:ℝ)) (E:=(5800462721/1000000000000:ℝ)) (C:=(38080384467/500000000000:ℝ)) (L:=(33645367/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n202523 N d hb hSeed) (n203104 N d hb hSeed) (n199727 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n203108 : subboxTail N d hb 8 ![14,14,16]≤(2899476641/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1011597516563/1000000000000:ℝ)) (E:=(2899476641/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n203105 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n203228 : subboxTail N d hb 14 ![14,16,16]≤(6281041/40000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(1340600887/200000000000:ℝ)) (B:=(6281041/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n199856 N d hb hSeed) (by norm_num)

private theorem n203229 : subboxRatio N d hb 8 ![14,16,16]≤(63337597297/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1011597516563/1000000000000:ℝ)) (P:=(63337597297/62500000000:ℝ)) (Y:=(6281041/40000000000:ℝ)) (E:=(1340600887/200000000000:ℝ)) (C:=(35766577929/125000000000:ℝ)) (L:=(11232567/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n203105 N d hb hSeed) (n203228 N d hb hSeed) (n199856 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n203234 : subboxTail N d hb 8 ![14,16,16]≤(6701079271/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(63337597297/62500000000:ℝ)) (E:=(6701079271/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n203229 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n203356 : subboxTail N d hb 14 ![16,16,16]≤(101337619/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(7755331997/1000000000000:ℝ)) (B:=(101337619/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n199987 N d hb hSeed) (by norm_num)

private theorem n203357 : subboxRatio N d hb 8 ![16,16,16]≤(203100955199/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(63337597297/62500000000:ℝ)) (P:=(203100955199/200000000000:ℝ)) (Y:=(101337619/500000000000:ℝ)) (E:=(7755331997/1000000000000:ℝ)) (C:=(296756403563/1000000000000:ℝ)) (L:=(30072587/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n203229 N d hb hSeed) (n203356 N d hb hSeed) (n199987 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n203365 : subboxTail N d hb 8 ![16,16,16]≤(7752853969/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(203100955199/200000000000:ℝ)) (E:=(7752853969/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n203357 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n203498 : subboxTail N d hb 8 ![8,8,10]≤(259934147/500000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(1771998409/200000000000:ℝ)) (B:=(259934147/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n200123 N d hb hSeed) (by norm_num)

private theorem n203499 : subboxRatio N d hb 5 ![8,8,10]≤(1017718592993/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(126710829867/125000000000:ℝ)) (P:=(1017718592993/1000000000000:ℝ)) (Y:=(259934147/500000000000:ℝ)) (E:=(1771998409/200000000000:ℝ)) (C:=(150998743307/1000000000000:ℝ)) (L:=(78499459/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n184764 N d hb hSeed) (n203498 N d hb hSeed) (n200123 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n203501 : subboxTail N d hb 5 ![8,8,10]≤(8859991947/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1017718592993/1000000000000:ℝ)) (E:=(8859991947/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n203499 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n203627 : subboxTail N d hb 8 ![8,10,10]≤(793342853/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(11538864429/1000000000000:ℝ)) (B:=(793342853/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n200266 N d hb hSeed) (by norm_num)

private theorem n203628 : subboxRatio N d hb 5 ![8,10,10]≤(12788433173/12500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1017718592993/1000000000000:ℝ)) (P:=(12788433173/12500000000:ℝ)) (Y:=(793342853/1000000000000:ℝ)) (E:=(11538864429/1000000000000:ℝ)) (C:=(167828312793/1000000000000:ℝ)) (L:=(8321587/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n203499 N d hb hSeed) (n203627 N d hb hSeed) (n200266 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n203631 : subboxTail N d hb 5 ![8,10,10]≤(5769431531/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(12788433173/12500000000:ℝ)) (E:=(5769431531/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n203628 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n203847 : subboxTail N d hb 8 ![10,10,10]≤(6123441/5000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(756808433/50000000000:ℝ)) (B:=(6123441/5000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n200496 N d hb hSeed) (by norm_num)

private theorem n203848 : subboxRatio N d hb 5 ![10,10,10]≤(515132690691/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(12788433173/12500000000:ℝ)) (P:=(515132690691/500000000000:ℝ)) (Y:=(6123441/5000000000:ℝ)) (E:=(756808433/50000000000:ℝ)) (C:=(93535481813/500000000000:ℝ)) (L:=(229103601/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n203628 N d hb hSeed) (n203847 N d hb hSeed) (n200496 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n203852 : subboxTail N d hb 5 ![10,10,10]≤(378403941/25000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(515132690691/500000000000:ℝ)) (E:=(378403941/25000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n203848 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n203853 : subboxTail N d hb 6 ![10,10,10]≤(6546644687/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(378403941/25000000000:ℝ)) (B:=(6546644687/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n203852 N d hb hSeed) (by norm_num)

private theorem n203854 : subboxRatio N d hb 6 ![10,10,10]≤(1013136147931/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(6546644687/1000000000000:ℝ)) (P:=(1013136147931/1000000000000:ℝ)) (n203853 N d hb hSeed) (by norm_num)

private theorem n203859 : subboxTail N d hb 7 ![10,10,10]≤(2831534771/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(378403941/25000000000:ℝ)) (B:=(2831534771/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n203852 N d hb hSeed) (by norm_num)

private theorem n203860 : subboxRatio N d hb 7 ![10,10,10]≤(251417771783/250000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(2831534771/1000000000000:ℝ)) (P:=(251417771783/250000000000:ℝ)) (n203859 N d hb hSeed) (by norm_num)

private theorem n204173 : subboxTail N d hb 10 ![10,10,12]≤(323762393/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=10) (Y:=(3607102479/1000000000000:ℝ)) (B:=(323762393/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n200849 N d hb hSeed) (by norm_num)

private theorem n204174 : subboxRatio N d hb 6 ![10,10,12]≤(254028180643/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1013136147931/1000000000000:ℝ)) (P:=(254028180643/250000000000:ℝ)) (Y:=(323762393/1000000000000:ℝ)) (E:=(3607102479/1000000000000:ℝ)) (C:=(200468102791/1000000000000:ℝ)) (L:=(2028251/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n203854 N d hb hSeed) (n204173 N d hb hSeed) (n200849 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n204177 : subboxTail N d hb 10 ![10,10,14]≤(81231643/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=10) (Y:=(242028331/125000000000:ℝ)) (B:=(81231643/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n201120 N d hb hSeed) (by norm_num)

private theorem n204178 : subboxRatio N d hb 7 ![10,10,12]≤(201442814599/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(251417771783/250000000000:ℝ)) (P:=(201442814599/200000000000:ℝ)) (Y:=(81231643/200000000000:ℝ)) (E:=(242028331/125000000000:ℝ)) (C:=(41953581769/200000000000:ℝ)) (L:=(85198959/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n203860 N d hb hSeed) (n204177 N d hb hSeed) (n201120 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n204180 : subboxTail N d hb 7 ![10,10,12]≤(3607083429/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=7) (P:=(201442814599/200000000000:ℝ)) (E:=(3607083429/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n204178 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n204181 : subboxTail N d hb 8 ![10,10,12]≤(1615022213/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=8) (Y:=(3607083429/1000000000000:ℝ)) (B:=(1615022213/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n204180 N d hb hSeed) (by norm_num)

private theorem n204182 : subboxRatio N d hb 8 ![10,10,12]≤(1003232652723/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(1615022213/1000000000000:ℝ)) (P:=(1003232652723/1000000000000:ℝ)) (n204181 N d hb hSeed) (by norm_num)

private theorem n204435 : subboxTail N d hb 12 ![10,10,16]≤(104884749/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(556008677/250000000000:ℝ)) (B:=(104884749/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n201498 N d hb hSeed) (by norm_num)

private theorem n204436 : subboxRatio N d hb 8 ![10,10,14]≤(1003872406209/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,10,12]) (b:=![10,10,14]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1003232652723/1000000000000:ℝ)) (P:=(1003872406209/1000000000000:ℝ)) (Y:=(104884749/1000000000000:ℝ)) (E:=(556008677/250000000000:ℝ)) (C:=(217162779371/1000000000000:ℝ)) (L:=(22777063/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n204182 N d hb hSeed) (n204435 N d hb hSeed) (n201498 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n204438 : subboxTail N d hb 8 ![10,10,14]≤(484052591/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=8) (P:=(1003872406209/1000000000000:ℝ)) (E:=(484052591/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n204436 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n204515 : subboxTail N d hb 10 ![10,12,12]≤(228757519/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(991387009/100000000000:ℝ)) (B:=(228757519/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n201204 N d hb hSeed) (by norm_num)

private theorem n204516 : subboxRatio N d hb 6 ![10,12,12]≤(1019825731267/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(254028180643/250000000000:ℝ)) (P:=(1019825731267/1000000000000:ℝ)) (Y:=(228757519/500000000000:ℝ)) (E:=(991387009/100000000000:ℝ)) (C:=(107411573619/500000000000:ℝ)) (L:=(4914241/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n204174 N d hb hSeed) (n204515 N d hb hSeed) (n201204 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n204520 : subboxTail N d hb 6 ![10,12,12]≤(1239229989/125000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(1019825731267/1000000000000:ℝ)) (E:=(1239229989/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n204516 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n204800 : subboxRatio N d hb 8 ![10,10,16]≤(15694500121/15625000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1003232652723/1000000000000:ℝ)) (P:=(15694500121/15625000000:ℝ)) (Y:=(104884749/1000000000000:ℝ)) (E:=(556008677/250000000000:ℝ)) (C:=(5894959093/125000000000:ℝ)) (L:=(494633/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n204182 N d hb hSeed) (n204435 N d hb hSeed) (n201498 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n204803 : subboxTail N d hb 8 ![10,10,16]≤(2224014873/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(15694500121/15625000000:ℝ)) (E:=(2224014873/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n204800 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n204966 : subboxTail N d hb 10 ![12,12,12]≤(6503997/10000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(2448714737/200000000000:ℝ)) (B:=(6503997/10000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n201680 N d hb hSeed) (by norm_num)

private theorem n204967 : subboxRatio N d hb 6 ![12,12,12]≤(32015104961/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(1019825731267/1000000000000:ℝ)) (P:=(32015104961/31250000000:ℝ)) (Y:=(6503997/10000000000:ℝ)) (E:=(2448714737/200000000000:ℝ)) (C:=(57620374307/250000000000:ℝ)) (L:=(18738137/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n204516 N d hb hSeed) (n204966 N d hb hSeed) (n201680 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n204973 : subboxTail N d hb 6 ![12,12,12]≤(12243514449/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(32015104961/31250000000:ℝ)) (E:=(12243514449/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n204967 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n204980 : subboxTail N d hb 8 ![12,12,12]≤(2821898991/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(12243514449/1000000000000:ℝ)) (B:=(2821898991/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n204973 N d hb hSeed) (by norm_num)

private theorem n204981 : subboxRatio N d hb 8 ![12,12,12]≤(125706470137/125000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(2821898991/1000000000000:ℝ)) (P:=(125706470137/125000000000:ℝ)) (n204980 N d hb hSeed) (by norm_num)

private theorem n205367 : subboxTail N d hb 12 ![12,12,16]≤(246291087/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(491144339/125000000000:ℝ)) (B:=(246291087/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n202419 N d hb hSeed) (by norm_num)

private theorem n205368 : subboxRatio N d hb 8 ![12,12,14]≤(503411989687/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(125706470137/125000000000:ℝ)) (P:=(503411989687/500000000000:ℝ)) (Y:=(246291087/1000000000000:ℝ)) (E:=(491144339/125000000000:ℝ)) (C:=(250365672599/1000000000000:ℝ)) (L:=(61662833/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n204981 N d hb hSeed) (n205367 N d hb hSeed) (n202419 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n205674 : subboxRatio N d hb 8 ![12,12,16]≤(1007858089961/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(125706470137/125000000000:ℝ)) (P:=(1007858089961/1000000000000:ℝ)) (Y:=(246291087/1000000000000:ℝ)) (E:=(491144339/125000000000:ℝ)) (C:=(1958842813/31250000000:ℝ)) (L:=(964891/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n204981 N d hb hSeed) (n205367 N d hb hSeed) (n202419 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n205677 : subboxTail N d hb 8 ![12,12,16]≤(3929105637/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1007858089961/1000000000000:ℝ)) (E:=(3929105637/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n205674 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n205681 : subboxTail N d hb 10 ![12,12,16]≤(983710103/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=10) (Y:=(3929105637/1000000000000:ℝ)) (B:=(983710103/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n205677 N d hb hSeed) (by norm_num)

private theorem n205775 : subboxTail N d hb 12 ![12,14,16]≤(328870857/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(4764495561/1000000000000:ℝ)) (B:=(328870857/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n202752 N d hb hSeed) (by norm_num)

private theorem n205776 : subboxRatio N d hb 8 ![12,14,14]≤(504132730163/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(503411989687/500000000000:ℝ)) (P:=(504132730163/500000000000:ℝ)) (Y:=(328870857/1000000000000:ℝ)) (E:=(4764495561/1000000000000:ℝ)) (C:=(131363356299/500000000000:ℝ)) (L:=(86403159/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n205368 N d hb hSeed) (n205775 N d hb hSeed) (n202752 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n205992 : subboxRatio N d hb 8 ![12,14,16]≤(504764283957/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(503411989687/500000000000:ℝ)) (P:=(504764283957/500000000000:ℝ)) (Y:=(328870857/1000000000000:ℝ)) (E:=(4764495561/1000000000000:ℝ)) (C:=(69025325513/1000000000000:ℝ)) (L:=(22700417/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n205368 N d hb hSeed) (n205775 N d hb hSeed) (n202752 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n205995 : subboxTail N d hb 8 ![12,14,16]≤(595549013/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(504764283957/500000000000:ℝ)) (E:=(595549013/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n205992 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n206333 : subboxTail N d hb 12 ![14,14,16]≤(441595273/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(2899476641/500000000000:ℝ)) (B:=(441595273/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n203108 N d hb hSeed) (by norm_num)

private theorem n206334 : subboxRatio N d hb 8 ![14,14,16]≤(252899271293/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(504132730163/500000000000:ℝ)) (P:=(252899271293/250000000000:ℝ)) (Y:=(441595273/1000000000000:ℝ)) (E:=(2899476641/500000000000:ℝ)) (C:=(609206871/8000000000:ℝ)) (L:=(33627859/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n205776 N d hb hSeed) (n206333 N d hb hSeed) (n203108 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n206337 : subboxTail N d hb 8 ![14,14,16]≤(1159747513/200000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(252899271293/250000000000:ℝ)) (E:=(1159747513/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n206334 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n206453 : subboxTail N d hb 14 ![14,16,16]≤(15694711/100000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(6701079271/1000000000000:ℝ)) (B:=(15694711/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n203234 N d hb hSeed) (by norm_num)

private theorem n206454 : subboxRatio N d hb 8 ![14,16,16]≤(506700498811/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(252899271293/250000000000:ℝ)) (P:=(506700498811/500000000000:ℝ)) (Y:=(15694711/100000000000:ℝ)) (E:=(6701079271/1000000000000:ℝ)) (C:=(143056038209/500000000000:ℝ)) (L:=(44904463/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n206334 N d hb hSeed) (n206453 N d hb hSeed) (n203234 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n206459 : subboxTail N d hb 8 ![14,16,16]≤(6700799669/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(506700498811/500000000000:ℝ)) (E:=(6700799669/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n206454 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n206578 : subboxTail N d hb 14 ![16,16,16]≤(202561921/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(7752853969/1000000000000:ℝ)) (B:=(202561921/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n203365 N d hb hSeed) (by norm_num)

private theorem n206579 : subboxRatio N d hb 8 ![16,16,16]≤(634690027/625000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(506700498811/500000000000:ℝ)) (P:=(634690027/625000000:ℝ)) (Y:=(202561921/1000000000000:ℝ)) (E:=(7752853969/1000000000000:ℝ)) (C:=(296732695071/1000000000000:ℝ)) (L:=(7513343/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n206454 N d hb hSeed) (n206578 N d hb hSeed) (n203365 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n206587 : subboxTail N d hb 8 ![16,16,16]≤(1550497501/200000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(634690027/625000000:ℝ)) (E:=(1550497501/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n206579 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n206600 : subboxTail N d hb 13 ![16,16,16]≤(185913853/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=13) (Y:=(1550497501/200000000000:ℝ)) (B:=(185913853/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n206587 N d hb hSeed) (by norm_num)

private theorem n206718 : subboxTail N d hb 8 ![8,8,10]≤(103973657/200000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(8859991947/1000000000000:ℝ)) (B:=(103973657/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n203501 N d hb hSeed) (by norm_num)

private theorem n206719 : subboxRatio N d hb 5 ![8,8,10]≤(1017718592983/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(126710829867/125000000000:ℝ)) (P:=(1017718592983/1000000000000:ℝ)) (Y:=(103973657/200000000000:ℝ)) (E:=(8859991947/1000000000000:ℝ)) (C:=(150998742677/1000000000000:ℝ)) (L:=(78499457/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n184764 N d hb hSeed) (n206718 N d hb hSeed) (n203501 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n206832 : subboxTail N d hb 8 ![8,10,10]≤(396671351/500000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(5769431531/500000000000:ℝ)) (B:=(396671351/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n203631 N d hb hSeed) (by norm_num)

private theorem n206833 : subboxRatio N d hb 5 ![8,10,10]≤(1023074653667/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1017718592983/1000000000000:ℝ)) (P:=(1023074653667/1000000000000:ℝ)) (Y:=(396671351/500000000000:ℝ)) (E:=(5769431531/500000000000:ℝ)) (C:=(10489269047/62500000000:ℝ)) (L:=(1664317/12500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n206719 N d hb hSeed) (n206832 N d hb hSeed) (n203631 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n206836 : subboxTail N d hb 5 ![8,10,10]≤(90147367/7812500000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(1023074653667/1000000000000:ℝ)) (E:=(90147367/7812500000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n206833 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n207032 : subboxTail N d hb 8 ![10,10,10]≤(612343387/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(378403941/25000000000:ℝ)) (B:=(612343387/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n203852 N d hb hSeed) (by norm_num)

private theorem n207033 : subboxRatio N d hb 5 ![10,10,10]≤(1030265379673/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1023074653667/1000000000000:ℝ)) (P:=(1030265379673/1000000000000:ℝ)) (Y:=(612343387/500000000000:ℝ)) (E:=(378403941/25000000000:ℝ)) (C:=(18707090921/100000000000:ℝ)) (L:=(57275817/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n206833 N d hb hSeed) (n207032 N d hb hSeed) (n203852 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n207037 : subboxTail N d hb 5 ![10,10,10]≤(3027231357/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1030265379673/1000000000000:ℝ)) (E:=(3027231357/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n207033 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n207038 : subboxTail N d hb 6 ![10,10,10]≤(6546644243/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(3027231357/200000000000:ℝ)) (B:=(6546644243/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n207037 N d hb hSeed) (by norm_num)

private theorem n207039 : subboxRatio N d hb 6 ![10,10,10]≤(1013136147037/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(6546644243/1000000000000:ℝ)) (P:=(1013136147037/1000000000000:ℝ)) (n207038 N d hb hSeed) (by norm_num)

private theorem n207044 : subboxTail N d hb 7 ![10,10,10]≤(2831534547/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(3027231357/200000000000:ℝ)) (B:=(2831534547/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n207037 N d hb hSeed) (by norm_num)

private theorem n207045 : subboxRatio N d hb 7 ![10,10,10]≤(502835543341/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(2831534547/1000000000000:ℝ)) (P:=(502835543341/500000000000:ℝ)) (n207044 N d hb hSeed) (by norm_num)

private theorem n207332 : subboxTail N d hb 10 ![10,10,12]≤(323759951/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=10) (Y:=(3607083429/1000000000000:ℝ)) (B:=(323759951/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n204180 N d hb hSeed) (by norm_num)

private theorem n207333 : subboxRatio N d hb 6 ![10,10,12]≤(254028179779/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1013136147037/1000000000000:ℝ)) (P:=(254028179779/250000000000:ℝ)) (Y:=(323759951/1000000000000:ℝ)) (E:=(3607083429/1000000000000:ℝ)) (C:=(100233900287/500000000000:ℝ)) (L:=(12980689/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n207039 N d hb hSeed) (n207332 N d hb hSeed) (n204180 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n207336 : subboxTail N d hb 10 ![10,10,14]≤(81230789/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=10) (Y:=(484052591/250000000000:ℝ)) (B:=(81230789/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n204438 N d hb hSeed) (by norm_num)

private theorem n207337 : subboxRatio N d hb 7 ![10,10,12]≤(503607034189/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(502835543341/500000000000:ℝ)) (P:=(503607034189/500000000000:ℝ)) (Y:=(81230789/200000000000:ℝ)) (E:=(484052591/250000000000:ℝ)) (C:=(41953493541/200000000000:ℝ)) (L:=(21299471/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n207045 N d hb hSeed) (n207336 N d hb hSeed) (n204438 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n207339 : subboxTail N d hb 7 ![10,10,12]≤(3607081121/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=7) (P:=(503607034189/500000000000:ℝ)) (E:=(3607081121/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n207337 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n207340 : subboxTail N d hb 8 ![10,10,12]≤(201877629/125000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=8) (Y:=(3607081121/1000000000000:ℝ)) (B:=(201877629/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n207339 N d hb hSeed) (by norm_num)

private theorem n207341 : subboxRatio N d hb 8 ![10,10,12]≤(1003232650357/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(201877629/125000000000:ℝ)) (P:=(1003232650357/1000000000000:ℝ)) (n207340 N d hb hSeed) (by norm_num)

private theorem n207576 : subboxTail N d hb 12 ![10,10,16]≤(52441673/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(2224014873/1000000000000:ℝ)) (B:=(52441673/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n204803 N d hb hSeed) (by norm_num)

private theorem n207577 : subboxRatio N d hb 8 ![10,10,14]≤(12548405027/12500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,10,12]) (b:=![10,10,14]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1003232650357/1000000000000:ℝ)) (P:=(12548405027/12500000000:ℝ)) (Y:=(52441673/500000000000:ℝ)) (E:=(2224014873/1000000000000:ℝ)) (C:=(108581147649/500000000000:ℝ)) (L:=(5694177/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n207341 N d hb hSeed) (n207576 N d hb hSeed) (n204803 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n207579 : subboxTail N d hb 8 ![10,10,14]≤(1936208339/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=8) (P:=(12548405027/12500000000:ℝ)) (E:=(1936208339/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n207577 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n207651 : subboxTail N d hb 10 ![10,12,12]≤(457512717/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(1239229989/125000000000:ℝ)) (B:=(457512717/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n204520 N d hb hSeed) (by norm_num)

private theorem n207652 : subboxRatio N d hb 6 ![10,12,12]≤(254956431219/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(254028179779/250000000000:ℝ)) (P:=(254956431219/250000000000:ℝ)) (Y:=(457512717/1000000000000:ℝ)) (E:=(1239229989/125000000000:ℝ)) (C:=(42964585859/200000000000:ℝ)) (L:=(49142111/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n207333 N d hb hSeed) (n207651 N d hb hSeed) (n204520 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n207656 : subboxTail N d hb 6 ![10,12,12]≤(2478459179/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(254956431219/250000000000:ℝ)) (E:=(2478459179/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n207652 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n207924 : subboxRatio N d hb 8 ![10,10,16]≤(200889600559/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1003232650357/1000000000000:ℝ)) (P:=(200889600559/200000000000:ℝ)) (Y:=(52441673/500000000000:ℝ)) (E:=(2224014873/1000000000000:ℝ)) (C:=(47159462499/1000000000000:ℝ)) (L:=(2473121/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n207341 N d hb hSeed) (n207576 N d hb hSeed) (n204803 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n207927 : subboxTail N d hb 8 ![10,10,16]≤(1112006199/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(200889600559/200000000000:ℝ)) (E:=(1112006199/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n207924 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n208077 : subboxTail N d hb 10 ![12,12,12]≤(81299307/125000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(12243514449/1000000000000:ℝ)) (B:=(81299307/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n204973 N d hb hSeed) (by norm_num)

private theorem n208078 : subboxRatio N d hb 6 ![12,12,12]≤(1024483346091/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(254956431219/250000000000:ℝ)) (P:=(1024483346091/1000000000000:ℝ)) (Y:=(81299307/125000000000:ℝ)) (E:=(12243514449/1000000000000:ℝ)) (C:=(11524056281/50000000000:ℝ)) (L:=(74951823/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n207652 N d hb hSeed) (n208077 N d hb hSeed) (n204973 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n208084 : subboxTail N d hb 6 ![12,12,12]≤(3060877029/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1024483346091/1000000000000:ℝ)) (E:=(3060877029/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n208078 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n208091 : subboxTail N d hb 8 ![12,12,12]≤(705474261/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(3060877029/250000000000:ℝ)) (B:=(705474261/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n208084 N d hb hSeed) (by norm_num)

private theorem n208092 : subboxRatio N d hb 8 ![12,12,12]≤(1005651757191/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(705474261/250000000000:ℝ)) (P:=(1005651757191/1000000000000:ℝ)) (n208091 N d hb hSeed) (by norm_num)

private theorem n208457 : subboxTail N d hb 12 ![12,12,16]≤(246286473/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(3929105637/1000000000000:ℝ)) (B:=(246286473/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n205677 N d hb hSeed) (by norm_num)

private theorem n208458 : subboxRatio N d hb 8 ![12,12,14]≤(1006823970751/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=10) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1005651757191/1000000000000:ℝ)) (P:=(1006823970751/1000000000000:ℝ)) (Y:=(246286473/1000000000000:ℝ)) (E:=(983710103/1000000000000:ℝ)) (C:=(62591222823/250000000000:ℝ)) (L:=(30830743/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n208092 N d hb hSeed) (n208457 N d hb hSeed) (n205681 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n208750 : subboxRatio N d hb 8 ![12,12,16]≤(1007858078933/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1005651757191/1000000000000:ℝ)) (P:=(1007858078933/1000000000000:ℝ)) (Y:=(246286473/1000000000000:ℝ)) (E:=(3929105637/1000000000000:ℝ)) (C:=(62682578621/1000000000000:ℝ)) (L:=(15437871/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n208092 N d hb hSeed) (n208457 N d hb hSeed) (n205677 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n208753 : subboxTail N d hb 8 ![12,12,16]≤(3929100123/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1007858078933/1000000000000:ℝ)) (E:=(3929100123/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n208750 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n208844 : subboxTail N d hb 12 ![12,14,16]≤(164430073/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(595549013/125000000000:ℝ)) (B:=(164430073/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n205995 N d hb hSeed) (by norm_num)

private theorem n208845 : subboxRatio N d hb 8 ![12,14,14]≤(504132720483/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1006823970751/1000000000000:ℝ)) (P:=(504132720483/500000000000:ℝ)) (Y:=(164430073/500000000000:ℝ)) (E:=(595549013/125000000000:ℝ)) (C:=(32840660829/125000000000:ℝ)) (L:=(21599969/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n208458 N d hb hSeed) (n208844 N d hb hSeed) (n205995 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n209051 : subboxRatio N d hb 8 ![12,14,16]≤(126191067871/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1006823970751/1000000000000:ℝ)) (P:=(126191067871/125000000000:ℝ)) (Y:=(164430073/500000000000:ℝ)) (E:=(595549013/125000000000:ℝ)) (C:=(17256144059/250000000000:ℝ)) (L:=(2837429/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n208458 N d hb hSeed) (n208844 N d hb hSeed) (n205995 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n209054 : subboxTail N d hb 8 ![12,14,16]≤(476437963/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(126191067871/125000000000:ℝ)) (E:=(476437963/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n209051 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n209377 : subboxTail N d hb 12 ![14,14,16]≤(55196329/125000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(1159747513/200000000000:ℝ)) (B:=(55196329/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n206337 N d hb hSeed) (by norm_num)

private theorem n209378 : subboxRatio N d hb 8 ![14,14,16]≤(1011597028583/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(504132720483/500000000000:ℝ)) (P:=(1011597028583/1000000000000:ℝ)) (Y:=(55196329/125000000000:ℝ)) (E:=(1159747513/200000000000:ℝ)) (C:=(38074721183/500000000000:ℝ)) (L:=(33625357/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n208845 N d hb hSeed) (n209377 N d hb hSeed) (n206337 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n209381 : subboxTail N d hb 8 ![14,14,16]≤(5798709267/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1011597028583/1000000000000:ℝ)) (E:=(5798709267/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n209378 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n209493 : subboxTail N d hb 14 ![14,16,16]≤(3138713/20000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(6700799669/1000000000000:ℝ)) (B:=(3138713/20000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n206459 N d hb hSeed) (by norm_num)

private theorem n209494 : subboxRatio N d hb 8 ![14,16,16]≤(6333755771/6250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1011597028583/1000000000000:ℝ)) (P:=(6333755771/6250000000:ℝ)) (Y:=(3138713/20000000000:ℝ)) (E:=(6700799669/1000000000000:ℝ)) (C:=(143054545899/500000000000:ℝ)) (L:=(11225179/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n209378 N d hb hSeed) (n209493 N d hb hSeed) (n206459 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n209499 : subboxTail N d hb 8 ![14,16,16]≤(6700762533/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(6333755771/6250000000:ℝ)) (E:=(6700762533/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n209494 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n209614 : subboxTail N d hb 14 ![16,16,16]≤(101272583/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(1550497501/200000000000:ℝ)) (B:=(101272583/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n206587 N d hb hSeed) (by norm_num)

private theorem n209615 : subboxRatio N d hb 8 ![16,16,16]≤(1015503944481/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=13) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(6333755771/6250000000:ℝ)) (P:=(1015503944481/1000000000000:ℝ)) (Y:=(101272583/500000000000:ℝ)) (E:=(185913853/500000000000:ℝ)) (C:=(37091148731/125000000000:ℝ)) (L:=(60101063/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n209494 N d hb hSeed) (n209614 N d hb hSeed) (n206600 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n209623 : subboxTail N d hb 8 ![16,16,16]≤(7752438137/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1015503944481/1000000000000:ℝ)) (E:=(7752438137/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n209615 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n209856 : subboxTail N d hb 8 ![8,10,10]≤(793342693/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(90147367/7812500000:ℝ)) (B:=(793342693/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n206836 N d hb hSeed) (by norm_num)

private theorem n209857 : subboxRatio N d hb 5 ![8,10,10]≤(1023074653657/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1017718592983/1000000000000:ℝ)) (P:=(1023074653657/1000000000000:ℝ)) (Y:=(793342693/1000000000000:ℝ)) (E:=(90147367/7812500000:ℝ)) (C:=(167828304317/1000000000000:ℝ)) (L:=(66572679/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n206719 N d hb hSeed) (n209856 N d hb hSeed) (n206836 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n209860 : subboxTail N d hb 5 ![8,10,10]≤(11538862971/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(1023074653657/1000000000000:ℝ)) (E:=(11538862971/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n209857 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n210037 : subboxTail N d hb 8 ![10,10,10]≤(1224686663/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(3027231357/200000000000:ℝ)) (B:=(1224686663/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n207037 N d hb hSeed) (by norm_num)

private theorem n210038 : subboxRatio N d hb 5 ![10,10,10]≤(128783172443/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(1023074653657/1000000000000:ℝ)) (P:=(128783172443/125000000000:ℝ)) (Y:=(1224686663/1000000000000:ℝ)) (E:=(3027231357/200000000000:ℝ)) (C:=(187070904951/1000000000000:ℝ)) (L:=(114551621/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n209857 N d hb hSeed) (n210037 N d hb hSeed) (n207037 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n210042 : subboxTail N d hb 5 ![10,10,10]≤(15136156721/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(128783172443/125000000000:ℝ)) (E:=(15136156721/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n210038 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n210043 : subboxTail N d hb 6 ![10,10,10]≤(654664421/100000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(15136156721/1000000000000:ℝ)) (B:=(654664421/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n210042 N d hb hSeed) (by norm_num)

private theorem n210044 : subboxRatio N d hb 6 ![10,10,10]≤(1013136146971/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(654664421/100000000000:ℝ)) (P:=(1013136146971/1000000000000:ℝ)) (n210043 N d hb hSeed) (by norm_num)

private theorem n210049 : subboxTail N d hb 7 ![10,10,10]≤(283153453/100000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(15136156721/1000000000000:ℝ)) (B:=(283153453/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n210042 N d hb hSeed) (by norm_num)

private theorem n210050 : subboxRatio N d hb 7 ![10,10,10]≤(125708885831/125000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(283153453/100000000000:ℝ)) (P:=(125708885831/125000000000:ℝ)) (n210049 N d hb hSeed) (by norm_num)

private theorem n210310 : subboxTail N d hb 10 ![10,10,12]≤(64751931/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=10) (Y:=(3607081121/1000000000000:ℝ)) (B:=(64751931/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n207339 N d hb hSeed) (by norm_num)

private theorem n210311 : subboxRatio N d hb 6 ![10,10,12]≤(1016112718747/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1013136146971/1000000000000:ℝ)) (P:=(1016112718747/1000000000000:ℝ)) (Y:=(64751931/200000000000:ℝ)) (E:=(3607081121/1000000000000:ℝ)) (C:=(200467763901/1000000000000:ℝ)) (L:=(32451687/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n210044 N d hb hSeed) (n210310 N d hb hSeed) (n207339 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n210314 : subboxTail N d hb 10 ![10,10,14]≤(203076707/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=10) (Y:=(1936208339/1000000000000:ℝ)) (B:=(203076707/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n207579 N d hb hSeed) (by norm_num)

private theorem n210315 : subboxRatio N d hb 7 ![10,10,12]≤(1007214067831/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(125708885831/125000000000:ℝ)) (P:=(1007214067831/1000000000000:ℝ)) (Y:=(203076707/500000000000:ℝ)) (E:=(1936208339/1000000000000:ℝ)) (C:=(41953482569/200000000000:ℝ)) (L:=(340791/4000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n210050 N d hb hSeed) (n210314 N d hb hSeed) (n207579 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n210317 : subboxTail N d hb 7 ![10,10,12]≤(3607080847/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=7) (P:=(1007214067831/1000000000000:ℝ)) (E:=(3607080847/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n210315 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n210318 : subboxTail N d hb 8 ![10,10,12]≤(403755223/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=8) (Y:=(3607080847/1000000000000:ℝ)) (B:=(403755223/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n210317 N d hb hSeed) (by norm_num)

private theorem n210319 : subboxRatio N d hb 8 ![10,10,12]≤(1003232650077/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(403755223/250000000000:ℝ)) (P:=(1003232650077/1000000000000:ℝ)) (n210318 N d hb hSeed) (by norm_num)

private theorem n210534 : subboxTail N d hb 12 ![10,10,16]≤(104883171/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(1112006199/500000000000:ℝ)) (B:=(104883171/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n207927 N d hb hSeed) (by norm_num)

private theorem n210535 : subboxRatio N d hb 8 ![10,10,14]≤(501936200837/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,10,12]) (b:=![10,10,14]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1003232650077/1000000000000:ℝ)) (P:=(501936200837/500000000000:ℝ)) (Y:=(104883171/1000000000000:ℝ)) (E:=(1112006199/500000000000:ℝ)) (C:=(217162234963/1000000000000:ℝ)) (L:=(22776663/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n210319 N d hb hSeed) (n210534 N d hb hSeed) (n207927 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n210537 : subboxTail N d hb 8 ![10,10,14]≤(60506503/31250000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=8) (P:=(501936200837/500000000000:ℝ)) (E:=(60506503/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n210535 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n210608 : subboxTail N d hb 10 ![10,12,12]≤(457512471/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(2478459179/250000000000:ℝ)) (B:=(457512471/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n207656 N d hb hSeed) (by norm_num)

private theorem n210609 : subboxRatio N d hb 6 ![10,12,12]≤(203965144839/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1016112718747/1000000000000:ℝ)) (P:=(203965144839/200000000000:ℝ)) (Y:=(457512471/1000000000000:ℝ)) (E:=(2478459179/250000000000:ℝ)) (C:=(26852863271/125000000000:ℝ)) (L:=(49142079/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n210311 N d hb hSeed) (n210608 N d hb hSeed) (n207656 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n210613 : subboxTail N d hb 6 ![10,12,12]≤(79310691/8000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(203965144839/200000000000:ℝ)) (E:=(79310691/8000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n210609 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n210619 : subboxTail N d hb 8 ![10,12,12]≤(532429779/250000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=8) (Y:=(79310691/8000000000:ℝ)) (B:=(532429779/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n210613 N d hb hSeed) (by norm_num)

private theorem n211007 : subboxTail N d hb 10 ![12,12,12]≤(130078779/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(3060877029/250000000000:ℝ)) (B:=(130078779/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n208084 N d hb hSeed) (by norm_num)

private theorem n211008 : subboxRatio N d hb 6 ![12,12,12]≤(1024483344739/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(203965144839/200000000000:ℝ)) (P:=(1024483344739/1000000000000:ℝ)) (Y:=(130078779/200000000000:ℝ)) (E:=(3060877029/250000000000:ℝ)) (C:=(230481085827/1000000000000:ℝ)) (L:=(149903491/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n210609 N d hb hSeed) (n211007 N d hb hSeed) (n208084 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n211014 : subboxTail N d hb 6 ![12,12,12]≤(12243507439/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1024483344739/1000000000000:ℝ)) (E:=(12243507439/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n211008 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n211021 : subboxTail N d hb 8 ![12,12,12]≤(705474209/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(12243507439/1000000000000:ℝ)) (B:=(705474209/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n211014 N d hb hSeed) (by norm_num)

private theorem n211022 : subboxRatio N d hb 8 ![12,12,12]≤(502825878387/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(705474209/250000000000:ℝ)) (P:=(502825878387/500000000000:ℝ)) (n211021 N d hb hSeed) (by norm_num)

private theorem n211366 : subboxTail N d hb 12 ![12,12,16]≤(123142977/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(3929100123/1000000000000:ℝ)) (B:=(123142977/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n208753 N d hb hSeed) (by norm_num)

private theorem n211367 : subboxRatio N d hb 8 ![12,12,14]≤(62926498113/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(502825878387/500000000000:ℝ)) (P:=(62926498113/62500000000:ℝ)) (Y:=(123142977/500000000000:ℝ)) (E:=(3929100123/1000000000000:ℝ)) (C:=(250364802831/1000000000000:ℝ)) (L:=(30830667/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n211022 N d hb hSeed) (n211366 N d hb hSeed) (n208753 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n211636 : subboxRatio N d hb 8 ![12,12,16]≤(503929038861/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(502825878387/500000000000:ℝ)) (P:=(503929038861/500000000000:ℝ)) (Y:=(123142977/500000000000:ℝ)) (E:=(3929100123/1000000000000:ℝ)) (C:=(62682534497/1000000000000:ℝ)) (L:=(15437827/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n211022 N d hb hSeed) (n211366 N d hb hSeed) (n208753 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n211639 : subboxTail N d hb 8 ![12,12,16]≤(3929099517/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(503929038861/500000000000:ℝ)) (E:=(3929099517/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n211636 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n211724 : subboxTail N d hb 12 ![12,14,16]≤(164429427/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(476437963/100000000000:ℝ)) (B:=(164429427/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n209054 N d hb hSeed) (by norm_num)

private theorem n211725 : subboxRatio N d hb 8 ![12,14,14]≤(201653087749/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(62926498113/62500000000:ℝ)) (P:=(201653087749/200000000000:ℝ)) (Y:=(164429427/500000000000:ℝ)) (E:=(476437963/100000000000:ℝ)) (C:=(10509004579/40000000000:ℝ)) (L:=(2159987/25000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n211367 N d hb hSeed) (n211724 N d hb hSeed) (n209054 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n211919 : subboxRatio N d hb 8 ![12,14,16]≤(1009528540089/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(62926498113/62500000000:ℝ)) (P:=(1009528540089/1000000000000:ℝ)) (Y:=(164429427/500000000000:ℝ)) (E:=(476437963/100000000000:ℝ)) (C:=(4314030361/62500000000:ℝ)) (L:=(22699313/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n211367 N d hb hSeed) (n211724 N d hb hSeed) (n209054 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n211922 : subboxTail N d hb 8 ![12,14,16]≤(4764378191/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(1009528540089/1000000000000:ℝ)) (E:=(4764378191/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n211919 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n212233 : subboxTail N d hb 12 ![14,14,16]≤(2207837/5000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(5798709267/1000000000000:ℝ)) (B:=(2207837/5000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n209381 N d hb hSeed) (by norm_num)

private theorem n212234 : subboxRatio N d hb 8 ![14,14,16]≤(1011597021587/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(201653087749/200000000000:ℝ)) (P:=(1011597021587/1000000000000:ℝ)) (Y:=(2207837/5000000000:ℝ)) (E:=(5798709267/1000000000000:ℝ)) (C:=(38074628307/500000000000:ℝ)) (L:=(33625029/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n211725 N d hb hSeed) (n212233 N d hb hSeed) (n209381 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n212237 : subboxTail N d hb 8 ![14,14,16]≤(5798705769/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1011597021587/1000000000000:ℝ)) (E:=(5798705769/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n212234 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n212344 : subboxTail N d hb 14 ![14,16,16]≤(9808383/62500000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(6700762533/1000000000000:ℝ)) (B:=(9808383/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n209499 N d hb hSeed) (by norm_num)

private theorem n212345 : subboxRatio N d hb 8 ![14,16,16]≤(253350228523/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1011597021587/1000000000000:ℝ)) (P:=(253350228523/250000000000:ℝ)) (Y:=(9808383/62500000000:ℝ)) (E:=(6700762533/1000000000000:ℝ)) (C:=(143054347709/500000000000:ℝ)) (L:=(22450109/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n212234 N d hb hSeed) (n212344 N d hb hSeed) (n209499 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n212350 : subboxTail N d hb 8 ![14,16,16]≤(3350378949/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(253350228523/250000000000:ℝ)) (E:=(3350378949/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n212345 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n212459 : subboxTail N d hb 14 ![16,16,16]≤(202542909/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(7752438137/1000000000000:ℝ)) (B:=(202542909/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n209623 N d hb hSeed) (by norm_num)

private theorem n212460 : subboxRatio N d hb 8 ![16,16,16]≤(40620157281/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(253350228523/250000000000:ℝ)) (P:=(40620157281/40000000000:ℝ)) (Y:=(202542909/1000000000000:ℝ)) (E:=(7752438137/1000000000000:ℝ)) (C:=(296728716437/1000000000000:ℝ)) (L:=(60100297/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n212345 N d hb hSeed) (n212459 N d hb hSeed) (n209623 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n212468 : subboxTail N d hb 8 ![16,16,16]≤(1938107977/250000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(40620157281/40000000000:ℝ)) (E:=(1938107977/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n212460 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n212684 : subboxTail N d hb 8 ![8,10,10]≤(198335673/250000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(11538862971/1000000000000:ℝ)) (B:=(198335673/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n209860 N d hb hSeed) (by norm_num)

private theorem n212685 : subboxRatio N d hb 5 ![8,10,10]≤(127884331707/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1017718592983/1000000000000:ℝ)) (P:=(127884331707/125000000000:ℝ)) (Y:=(198335673/250000000000:ℝ)) (E:=(11538862971/1000000000000:ℝ)) (C:=(5244634507/31250000000:ℝ)) (L:=(66572679/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n206719 N d hb hSeed) (n212684 N d hb hSeed) (n209860 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n212842 : subboxTail N d hb 8 ![10,10,10]≤(244937331/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(15136156721/1000000000000:ℝ)) (B:=(244937331/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n210042 N d hb hSeed) (by norm_num)

private theorem n212843 : subboxRatio N d hb 5 ![10,10,10]≤(206053075907/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(127884331707/125000000000:ℝ)) (P:=(206053075907/200000000000:ℝ)) (Y:=(244937331/200000000000:ℝ)) (E:=(15136156721/1000000000000:ℝ)) (C:=(23383863083/125000000000:ℝ)) (L:=(5727581/25000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n212685 N d hb hSeed) (n212842 N d hb hSeed) (n210042 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n212847 : subboxTail N d hb 5 ![10,10,10]≤(3784039179/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(206053075907/200000000000:ℝ)) (E:=(3784039179/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n212843 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n212848 : subboxTail N d hb 6 ![10,10,10]≤(6546644207/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(3784039179/250000000000:ℝ)) (B:=(6546644207/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n212847 N d hb hSeed) (by norm_num)

private theorem n212849 : subboxRatio N d hb 6 ![10,10,10]≤(202627229393/200000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(6546644207/1000000000000:ℝ)) (P:=(202627229393/200000000000:ℝ)) (n212848 N d hb hSeed) (by norm_num)

private theorem n212853 : subboxTail N d hb 7 ![10,10,10]≤(2831534529/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(3784039179/250000000000:ℝ)) (B:=(2831534529/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n212847 N d hb hSeed) (by norm_num)

private theorem n212854 : subboxRatio N d hb 7 ![10,10,10]≤(502835543323/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(2831534529/1000000000000:ℝ)) (P:=(502835543323/500000000000:ℝ)) (n212853 N d hb hSeed) (by norm_num)

private theorem n213086 : subboxTail N d hb 10 ![10,10,12]≤(16187981/50000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=10) (Y:=(3607080847/1000000000000:ℝ)) (B:=(16187981/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n210317 N d hb hSeed) (by norm_num)

private theorem n213087 : subboxRatio N d hb 6 ![10,10,12]≤(1016112718707/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(202627229393/200000000000:ℝ)) (P:=(1016112718707/1000000000000:ℝ)) (Y:=(16187981/50000000000:ℝ)) (E:=(3607080847/1000000000000:ℝ)) (C:=(40093551921/200000000000:ℝ)) (L:=(12980673/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n212849 N d hb hSeed) (n213086 N d hb hSeed) (n210317 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n213090 : subboxTail N d hb 10 ![10,10,14]≤(8123067/20000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=10) (Y:=(60506503/31250000000:ℝ)) (B:=(8123067/20000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n210537 N d hb hSeed) (by norm_num)

private theorem n213091 : subboxRatio N d hb 7 ![10,10,12]≤(1007214067767/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(502835543323/500000000000:ℝ)) (P:=(1007214067767/1000000000000:ℝ)) (Y:=(8123067/20000000000:ℝ)) (E:=(60506503/31250000000:ℝ)) (C:=(209767406117/1000000000000:ℝ)) (L:=(42598867/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n212854 N d hb hSeed) (n213090 N d hb hSeed) (n210537 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n213093 : subboxTail N d hb 7 ![10,10,12]≤(721416163/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=7) (P:=(1007214067767/1000000000000:ℝ)) (E:=(721416163/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n213091 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n213357 : subboxTail N d hb 10 ![10,12,12]≤(91502489/200000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(79310691/8000000000:ℝ)) (B:=(91502489/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n210613 N d hb hSeed) (by norm_num)

private theorem n213358 : subboxRatio N d hb 6 ![10,12,12]≤(509912862061/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1016112718707/1000000000000:ℝ)) (P:=(509912862061/500000000000:ℝ)) (Y:=(91502489/200000000000:ℝ)) (E:=(532429779/250000000000:ℝ)) (C:=(42964580781/200000000000:ℝ)) (L:=(12285519/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n213087 N d hb hSeed) (n213357 N d hb hSeed) (n210619 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n213362 : subboxTail N d hb 6 ![10,12,12]≤(9913836339/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(509912862061/500000000000:ℝ)) (E:=(9913836339/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n213358 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n213724 : subboxTail N d hb 10 ![12,12,12]≤(130078767/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(12243507439/1000000000000:ℝ)) (B:=(130078767/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n211014 N d hb hSeed) (by norm_num)

private theorem n213725 : subboxRatio N d hb 6 ![12,12,12]≤(204896668919/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(509912862061/500000000000:ℝ)) (P:=(204896668919/200000000000:ℝ)) (Y:=(130078767/200000000000:ℝ)) (E:=(12243507439/1000000000000:ℝ)) (C:=(7202533799/31250000000:ℝ)) (L:=(74951737/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n213358 N d hb hSeed) (n213724 N d hb hSeed) (n211014 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n213731 : subboxTail N d hb 6 ![12,12,12]≤(12243507367/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(204896668919/200000000000:ℝ)) (E:=(12243507367/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n213725 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n213738 : subboxTail N d hb 8 ![12,12,12]≤(1410948407/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(12243507367/1000000000000:ℝ)) (B:=(1410948407/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n213731 N d hb hSeed) (by norm_num)

private theorem n213739 : subboxRatio N d hb 8 ![12,12,12]≤(100565175673/100000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(1410948407/500000000000:ℝ)) (P:=(100565175673/100000000000:ℝ)) (n213738 N d hb hSeed) (by norm_num)

private theorem n213744 : subboxTail N d hb 9 ![12,12,12]≤(677374393/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=9) (Y:=(12243507367/1000000000000:ℝ)) (B:=(677374393/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n213731 N d hb hSeed) (by norm_num)

private theorem n214057 : subboxTail N d hb 12 ![12,12,16]≤(246285897/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(3929099517/1000000000000:ℝ)) (B:=(246285897/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n211639 N d hb hSeed) (by norm_num)

private theorem n214058 : subboxRatio N d hb 8 ![12,12,14]≤(503411984853/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(100565175673/100000000000:ℝ)) (P:=(503411984853/500000000000:ℝ)) (Y:=(246285897/1000000000000:ℝ)) (E:=(3929099517/1000000000000:ℝ)) (C:=(250364793167/1000000000000:ℝ)) (L:=(61661317/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n213739 N d hb hSeed) (n214057 N d hb hSeed) (n211639 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n214060 : subboxTail N d hb 8 ![12,12,14]≤(13328221/3906250000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(503411984853/500000000000:ℝ)) (E:=(13328221/3906250000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n214058 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n214302 : subboxRatio N d hb 8 ![12,12,16]≤(1007858077591/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(100565175673/100000000000:ℝ)) (P:=(1007858077591/1000000000000:ℝ)) (Y:=(246285897/1000000000000:ℝ)) (E:=(3929099517/1000000000000:ℝ)) (C:=(31341264829/500000000000:ℝ)) (L:=(15437823/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n213739 N d hb hSeed) (n214057 N d hb hSeed) (n211639 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n214305 : subboxTail N d hb 8 ![12,12,16]≤(982274863/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1007858077591/1000000000000:ℝ)) (E:=(982274863/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n214302 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n214315 : subboxTail N d hb 12 ![12,12,16]≤(246285891/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(982274863/250000000000:ℝ)) (B:=(246285891/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n214305 N d hb hSeed) (by norm_num)

private theorem n214387 : subboxTail N d hb 12 ![12,14,16]≤(65771741/200000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(4764378191/1000000000000:ℝ)) (B:=(65771741/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n211922 N d hb hSeed) (by norm_num)

private theorem n214388 : subboxRatio N d hb 8 ![12,14,14]≤(1008265438497/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(503411984853/500000000000:ℝ)) (P:=(1008265438497/1000000000000:ℝ)) (Y:=(65771741/200000000000:ℝ)) (E:=(4764378191/1000000000000:ℝ)) (C:=(262725094633/1000000000000:ℝ)) (L:=(43199717/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n214058 N d hb hSeed) (n214387 N d hb hSeed) (n211922 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n214570 : subboxRatio N d hb 8 ![12,14,16]≤(504764269883/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(503411984853/500000000000:ℝ)) (P:=(504764269883/500000000000:ℝ)) (Y:=(65771741/200000000000:ℝ)) (E:=(4764378191/1000000000000:ℝ)) (C:=(1380489507/20000000000:ℝ)) (L:=(22699299/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n214058 N d hb hSeed) (n214387 N d hb hSeed) (n211922 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n214573 : subboxTail N d hb 8 ![12,14,16]≤(4764378029/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(504764269883/500000000000:ℝ)) (E:=(4764378029/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n214570 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n214861 : subboxTail N d hb 12 ![14,14,16]≤(441567/1000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(5798705769/1000000000000:ℝ)) (B:=(441567/1000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n212237 N d hb hSeed) (by norm_num)

private theorem n214862 : subboxRatio N d hb 8 ![14,14,16]≤(1011597020757/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1008265438497/1000000000000:ℝ)) (P:=(1011597020757/1000000000000:ℝ)) (Y:=(441567/1000000000:ℝ)) (E:=(5798705769/1000000000000:ℝ)) (C:=(76149233569/1000000000000:ℝ)) (L:=(8406247/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n214388 N d hb hSeed) (n214861 N d hb hSeed) (n212237 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n214865 : subboxTail N d hb 8 ![14,14,16]≤(2899352677/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1011597020757/1000000000000:ℝ)) (E:=(2899352677/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n214862 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n214966 : subboxTail N d hb 14 ![14,16,16]≤(78466969/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(3350378949/500000000000:ℝ)) (B:=(78466969/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n212350 N d hb hSeed) (by norm_num)

private theorem n214967 : subboxRatio N d hb 8 ![14,16,16]≤(202680182597/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1011597020757/1000000000000:ℝ)) (P:=(202680182597/200000000000:ℝ)) (Y:=(78466969/500000000000:ℝ)) (E:=(3350378949/500000000000:ℝ)) (C:=(143054322961/500000000000:ℝ)) (L:=(11225039/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n214862 N d hb hSeed) (n214966 N d hb hSeed) (n212350 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n214972 : subboxTail N d hb 8 ![14,16,16]≤(209398667/31250000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(202680182597/200000000000:ℝ)) (E:=(209398667/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n214967 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n215075 : subboxTail N d hb 14 ![16,16,16]≤(6329457/31250000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(1938107977/250000000000:ℝ)) (B:=(6329457/31250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n212468 N d hb hSeed) (by norm_num)

private theorem n215076 : subboxRatio N d hb 8 ![16,16,16]≤(507751965263/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(202680182597/200000000000:ℝ)) (P:=(507751965263/500000000000:ℝ)) (Y:=(6329457/31250000000:ℝ)) (E:=(1938107977/250000000000:ℝ)) (C:=(296728656733/1000000000000:ℝ)) (L:=(300501/5000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n214967 N d hb hSeed) (n215075 N d hb hSeed) (n212468 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n215084 : subboxTail N d hb 8 ![16,16,16]≤(3876215579/500000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(507751965263/500000000000:ℝ)) (E:=(3876215579/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n215076 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n215654 : subboxTail N d hb 10 ![10,10,12]≤(632343/1953125000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=10) (Y:=(721416163/200000000000:ℝ)) (B:=(632343/1953125000:ℝ)) (by decide) (by norm_num) (by norm_num) (n213093 N d hb hSeed) (by norm_num)

private theorem n215655 : subboxRatio N d hb 6 ![10,10,12]≤(1016112718703/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(202627229393/200000000000:ℝ)) (P:=(1016112718703/1000000000000:ℝ)) (Y:=(632343/1953125000:ℝ)) (E:=(721416163/200000000000:ℝ)) (C:=(10023387957/50000000000:ℝ)) (L:=(16225841/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n212849 N d hb hSeed) (n215654 N d hb hSeed) (n213093 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n215896 : subboxTail N d hb 10 ![10,12,12]≤(228756221/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(9913836339/1000000000000:ℝ)) (B:=(228756221/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n213362 N d hb hSeed) (by norm_num)

private theorem n215897 : subboxRatio N d hb 6 ![10,12,12]≤(509912862057/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1016112718703/1000000000000:ℝ)) (P:=(509912862057/500000000000:ℝ)) (Y:=(228756221/500000000000:ℝ)) (E:=(9913836339/1000000000000:ℝ)) (C:=(53705725861/250000000000:ℝ)) (L:=(98284151/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n215655 N d hb hSeed) (n215896 N d hb hSeed) (n213362 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n216224 : subboxTail N d hb 10 ![12,12,12]≤(650393829/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(12243507367/1000000000000:ℝ)) (B:=(650393829/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n213731 N d hb hSeed) (by norm_num)

private theorem n216225 : subboxRatio N d hb 6 ![12,12,12]≤(1024483344579/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=9) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(509912862057/500000000000:ℝ)) (P:=(1024483344579/1000000000000:ℝ)) (Y:=(650393829/1000000000000:ℝ)) (E:=(677374393/500000000000:ℝ)) (C:=(23048108139/100000000000:ℝ)) (L:=(149903473/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n215897 N d hb hSeed) (n216224 N d hb hSeed) (n213744 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n216231 : subboxTail N d hb 6 ![12,12,12]≤(12243507359/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1024483344579/1000000000000:ℝ)) (E:=(12243507359/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n216225 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n216232 : subboxTail N d hb 7 ![12,12,12]≤(5877917521/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=7) (Y:=(12243507359/1000000000000:ℝ)) (B:=(5877917521/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n216231 N d hb hSeed) (by norm_num)

private theorem n216233 : subboxRatio N d hb 7 ![12,12,12]≤(1011790384957/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=7) (Y:=(5877917521/1000000000000:ℝ)) (P:=(1011790384957/1000000000000:ℝ)) (n216232 N d hb hSeed) (by norm_num)

private theorem n216237 : subboxTail N d hb 8 ![12,12,12]≤(705474203/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(12243507359/1000000000000:ℝ)) (B:=(705474203/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n216231 N d hb hSeed) (by norm_num)

private theorem n216238 : subboxRatio N d hb 8 ![12,12,12]≤(502825878363/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(705474203/250000000000:ℝ)) (P:=(502825878363/500000000000:ℝ)) (n216237 N d hb hSeed) (by norm_num)

private theorem n216524 : subboxTail N d hb 12 ![12,12,14]≤(39861003/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=12) (Y:=(13328221/3906250000:ℝ)) (B:=(39861003/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n214060 N d hb hSeed) (by norm_num)

private theorem n216525 : subboxRatio N d hb 7 ![12,12,14]≤(126744475829/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1011790384957/1000000000000:ℝ)) (P:=(126744475829/125000000000:ℝ)) (Y:=(39861003/200000000000:ℝ)) (E:=(13328221/3906250000:ℝ)) (C:=(472044647/1953125000:ℝ)) (L:=(48169403/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n216233 N d hb hSeed) (n216524 N d hb hSeed) (n214060 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n216532 : subboxRatio N d hb 8 ![12,12,14]≤(1006823969697/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(502825878363/500000000000:ℝ)) (P:=(1006823969697/1000000000000:ℝ)) (Y:=(246285891/1000000000000:ℝ)) (E:=(982274863/250000000000:ℝ)) (C:=(62591198047/250000000000:ℝ)) (L:=(12332263/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n216238 N d hb hSeed) (n214315 N d hb hSeed) (n214305 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n216748 : subboxRatio N d hb 8 ![12,12,16]≤(1007858077579/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(502825878363/500000000000:ℝ)) (P:=(1007858077579/1000000000000:ℝ)) (Y:=(246285891/1000000000000:ℝ)) (E:=(982274863/250000000000:ℝ)) (C:=(62682529167/1000000000000:ℝ)) (L:=(7718911/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n216238 N d hb hSeed) (n214315 N d hb hSeed) (n214305 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n216751 : subboxTail N d hb 8 ![12,12,16]≤(1964549723/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1007858077579/1000000000000:ℝ)) (E:=(1964549723/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n216748 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n216754 : subboxTail N d hb 10 ![12,12,16]≤(491854083/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=10) (Y:=(1964549723/500000000000:ℝ)) (B:=(491854083/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n216751 N d hb hSeed) (by norm_num)

private theorem n216822 : subboxTail N d hb 12 ![12,14,16]≤(328858689/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(4764378029/1000000000000:ℝ)) (B:=(328858689/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n214573 N d hb hSeed) (by norm_num)

private theorem n216823 : subboxRatio N d hb 8 ![12,14,14]≤(126033179809/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1006823969697/1000000000000:ℝ)) (P:=(126033179809/125000000000:ℝ)) (Y:=(328858689/1000000000000:ℝ)) (E:=(4764378029/1000000000000:ℝ)) (C:=(65681273177/250000000000:ℝ)) (L:=(86399429/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n216532 N d hb hSeed) (n216822 N d hb hSeed) (n214573 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n216827 : subboxTail N d hb 8 ![12,14,14]≤(4132789823/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=8) (P:=(126033179809/125000000000:ℝ)) (E:=(4132789823/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n216823 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n216987 : subboxRatio N d hb 8 ![12,14,16]≤(504764269867/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1006823969697/1000000000000:ℝ)) (P:=(504764269867/500000000000:ℝ)) (Y:=(328858689/1000000000000:ℝ)) (E:=(4764378029/1000000000000:ℝ)) (C:=(69024474339/1000000000000:ℝ)) (L:=(11349649/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n216532 N d hb hSeed) (n216822 N d hb hSeed) (n214573 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n216990 : subboxTail N d hb 8 ![12,14,16]≤(4764378013/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(504764269867/500000000000:ℝ)) (E:=(4764378013/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n216987 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n216996 : subboxTail N d hb 11 ![12,14,16]≤(641591411/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=11) (Y:=(4764378013/1000000000000:ℝ)) (B:=(641591411/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n216990 N d hb hSeed) (by norm_num)

private theorem n217072 : subboxTail N d hb 12 ![14,14,16]≤(441566953/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(2899352677/500000000000:ℝ)) (B:=(441566953/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n214865 N d hb hSeed) (by norm_num)

private theorem n217073 : subboxRatio N d hb 8 ![14,14,14]≤(505023357387/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(126033179809/125000000000:ℝ)) (P:=(505023357387/500000000000:ℝ)) (Y:=(441566953/1000000000000:ℝ)) (E:=(2899352677/500000000000:ℝ)) (C:=(275951501017/1000000000000:ℝ)) (L:=(121851063/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n216823 N d hb hSeed) (n217072 N d hb hSeed) (n214865 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n217079 : subboxTail N d hb 8 ![14,14,14]≤(2511742077/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=8) (P:=(505023357387/500000000000:ℝ)) (E:=(2511742077/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n217073 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n217089 : subboxTail N d hb 12 ![14,14,14]≤(22252949/62500000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=8) (t:=12) (Y:=(2511742077/500000000000:ℝ)) (B:=(22252949/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n217079 N d hb hSeed) (by norm_num)

private theorem n217258 : subboxRatio N d hb 8 ![14,14,16]≤(202319404133/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(126033179809/125000000000:ℝ)) (P:=(202319404133/200000000000:ℝ)) (Y:=(441566953/1000000000000:ℝ)) (E:=(2899352677/500000000000:ℝ)) (C:=(38074615457/500000000000:ℝ)) (L:=(33624983/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n216823 N d hb hSeed) (n217072 N d hb hSeed) (n214865 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n217261 : subboxTail N d hb 8 ![14,14,16]≤(1449676327/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(202319404133/200000000000:ℝ)) (E:=(1449676327/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n217258 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n217268 : subboxTail N d hb 11 ![14,14,16]≤(420291089/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=11) (Y:=(1449676327/250000000000:ℝ)) (B:=(420291089/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n217261 N d hb hSeed) (by norm_num)

private theorem n217276 : subboxTail N d hb 14 ![14,14,16]≤(60925531/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(1449676327/250000000000:ℝ)) (B:=(60925531/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n217261 N d hb hSeed) (by norm_num)

private theorem n217353 : subboxTail N d hb 14 ![14,16,16]≤(39233479/250000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(209398667/31250000000:ℝ)) (B:=(39233479/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n214972 N d hb hSeed) (by norm_num)

private theorem n217354 : subboxRatio N d hb 8 ![14,16,16]≤(1013400912861/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(202319404133/200000000000:ℝ)) (P:=(1013400912861/1000000000000:ℝ)) (Y:=(39233479/250000000000:ℝ)) (E:=(209398667/31250000000:ℝ)) (C:=(143054320219/500000000000:ℝ)) (L:=(44900149/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n217258 N d hb hSeed) (n217353 N d hb hSeed) (n214972 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n217359 : subboxTail N d hb 8 ![14,16,16]≤(3350378641/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1013400912861/1000000000000:ℝ)) (E:=(3350378641/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n217354 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n217457 : subboxTail N d hb 14 ![16,16,16]≤(20254259/100000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(3876215579/500000000000:ℝ)) (B:=(20254259/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n215084 N d hb hSeed) (by norm_num)

private theorem n217458 : subboxRatio N d hb 8 ![16,16,16]≤(203100786071/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1013400912861/1000000000000:ℝ)) (P:=(203100786071/200000000000:ℝ)) (Y:=(20254259/100000000000:ℝ)) (E:=(3876215579/500000000000:ℝ)) (C:=(296728649699/1000000000000:ℝ)) (L:=(60100189/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n217354 N d hb hSeed) (n217457 N d hb hSeed) (n215084 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n217466 : subboxTail N d hb 8 ![16,16,16]≤(7752431073/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(203100786071/200000000000:ℝ)) (E:=(7752431073/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n217458 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n217478 : subboxTail N d hb 13 ![16,16,16]≤(92955827/250000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=13) (Y:=(7752431073/1000000000000:ℝ)) (B:=(92955827/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n217466 N d hb hSeed) (by norm_num)

private theorem n218772 : subboxRatio N d hb 8 ![12,12,14]≤(31463249053/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=10) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(502825878363/500000000000:ℝ)) (P:=(31463249053/31250000000:ℝ)) (Y:=(246285891/1000000000000:ℝ)) (E:=(491854083/500000000000:ℝ)) (C:=(125182396321/500000000000:ℝ)) (L:=(15415329/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n216238 N d hb hSeed) (n214315 N d hb hSeed) (n216754 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n219006 : subboxTail N d hb 12 ![12,14,14]≤(132841871/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=8) (t:=12) (Y:=(4132789823/1000000000000:ℝ)) (B:=(132841871/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n216827 N d hb hSeed) (by norm_num)

private theorem n219007 : subboxRatio N d hb 7 ![12,14,14]≤(1016547182503/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(126744475829/125000000000:ℝ)) (P:=(1016547182503/1000000000000:ℝ)) (Y:=(132841871/500000000000:ℝ)) (E:=(4132789823/1000000000000:ℝ)) (C:=(1980846673/7812500000:ℝ)) (L:=(421023/6250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n216525 N d hb hSeed) (n219006 N d hb hSeed) (n216827 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n219014 : subboxTail N d hb 12 ![12,14,16]≤(328858687/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(4764378013/1000000000000:ℝ)) (B:=(328858687/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n216990 N d hb hSeed) (by norm_num)

private theorem n219015 : subboxRatio N d hb 8 ![12,14,14]≤(1008265438469/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(31463249053/31250000000:ℝ)) (P:=(1008265438469/1000000000000:ℝ)) (Y:=(328858687/1000000000000:ℝ)) (E:=(641591411/1000000000000:ℝ)) (C:=(52545018569/200000000000:ℝ)) (L:=(86399429/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n218772 N d hb hSeed) (n219014 N d hb hSeed) (n216996 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n219225 : subboxTail N d hb 12 ![14,14,16]≤(110391737/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(1449676327/250000000000:ℝ)) (B:=(110391737/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n217261 N d hb hSeed) (by norm_num)

private theorem n219226 : subboxRatio N d hb 8 ![14,14,14]≤(202009342953/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1008265438469/1000000000000:ℝ)) (P:=(202009342953/200000000000:ℝ)) (Y:=(110391737/250000000000:ℝ)) (E:=(420291089/500000000000:ℝ)) (C:=(137975750551/500000000000:ℝ)) (L:=(60925531/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n219015 N d hb hSeed) (n219225 N d hb hSeed) (n217268 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n219232 : subboxTail N d hb 8 ![14,14,14]≤(5023484149/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=8) (P:=(202009342953/200000000000:ℝ)) (E:=(5023484149/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n219226 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n219379 : subboxRatio N d hb 7 ![14,14,16]≤(40903319603/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1016547182503/1000000000000:ℝ)) (P:=(40903319603/40000000000:ℝ)) (Y:=(22252949/62500000000:ℝ)) (E:=(5023484149/1000000000000:ℝ)) (C:=(70876541747/1000000000000:ℝ)) (L:=(25235393/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n219007 N d hb hSeed) (n217089 N d hb hSeed) (n219232 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n219389 : subboxRatio N d hb 8 ![14,14,16]≤(202319404131/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1008265438469/1000000000000:ℝ)) (P:=(202319404131/200000000000:ℝ)) (Y:=(110391737/250000000000:ℝ)) (E:=(1449676327/250000000000:ℝ)) (C:=(1189831729/15625000000:ℝ)) (L:=(33624983/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n219015 N d hb hSeed) (n219225 N d hb hSeed) (n217261 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n219392 : subboxTail N d hb 8 ![14,14,16]≤(5798705303/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(202319404131/200000000000:ℝ)) (E:=(5798705303/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n219389 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n219465 : subboxRatio N d hb 7 ![14,16,16]≤(1025958859277/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![7,14,16]) (c₂:=![14,14,16])
    (A:=(40903319603/40000000000:ℝ)) (P:=(1025958859277/1000000000000:ℝ)) (Y:=(60925531/500000000000:ℝ)) (E:=(5798705303/1000000000000:ℝ)) (C:=(275951500709/1000000000000:ℝ)) (L:=(33624983/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n219379 N d hb hSeed) (n217276 N d hb hSeed) (n219392 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n219474 : subboxTail N d hb 14 ![14,16,16]≤(156933913/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(3350378641/500000000000:ℝ)) (B:=(156933913/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n217359 N d hb hSeed) (by norm_num)

private theorem n219475 : subboxRatio N d hb 8 ![14,16,16]≤(1013400912847/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(202319404131/200000000000:ℝ)) (P:=(1013400912847/1000000000000:ℝ)) (Y:=(156933913/1000000000000:ℝ)) (E:=(3350378641/500000000000:ℝ)) (C:=(286108639497/1000000000000:ℝ)) (L:=(11225037/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n219389 N d hb hSeed) (n219474 N d hb hSeed) (n217359 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n219479 : subboxTail N d hb 8 ![14,16,16]≤(268030291/40000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1013400912847/1000000000000:ℝ)) (E:=(268030291/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n219475 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n219553 : subboxRatio N d hb 7 ![16,16,16]≤(1029860318713/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![7,16,16]) (c₂:=![14,16,16])
    (A:=(1025958859277/1000000000000:ℝ)) (P:=(1029860318713/1000000000000:ℝ)) (Y:=(156933913/1000000000000:ℝ)) (E:=(268030291/40000000000:ℝ)) (C:=(286108639597/1000000000000:ℝ)) (L:=(11225037/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n219465 N d hb hSeed) (n219474 N d hb hSeed) (n219479 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n219560 : subboxTail N d hb 14 ![16,16,16]≤(101271293/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(7752431073/1000000000000:ℝ)) (B:=(101271293/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n217466 N d hb hSeed) (by norm_num)

private theorem n219561 : subboxTail N d hb 7 ![16,16,16]≤(1492310511/100000000000:ℝ) :=
  tail_R3_cap N d hb ![16,16,16] (t:=7) (P:=(1029860318713/1000000000000:ℝ)) (E:=(1492310511/100000000000:ℝ)) (C:=(101271293/500000000000:ℝ)) (by norm_num) (by norm_num) (n219553 N d hb hSeed) (n219560 N d hb hSeed) (by norm_num)

private theorem n219565 : subboxRatio N d hb 8 ![16,16,16]≤(31734497823/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=13) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1013400912847/1000000000000:ℝ)) (P:=(31734497823/31250000000:ℝ)) (Y:=(101271293/500000000000:ℝ)) (E:=(92955827/250000000000:ℝ)) (C:=(296728649889/1000000000000:ℝ)) (L:=(15025047/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n219475 N d hb hSeed) (n219560 N d hb hSeed) (n217478 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n219573 : subboxTail N d hb 8 ![16,16,16]≤(7752431063/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(31734497823/31250000000:ℝ)) (E:=(7752431063/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n219565 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n221320 : subboxTail N d hb 12 ![14,14,16]≤(441566947/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(5798705303/1000000000000:ℝ)) (B:=(441566947/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n219392 N d hb hSeed) (by norm_num)

private theorem n221321 : subboxRatio N d hb 8 ![14,14,16]≤(1011597020653/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1008265438469/1000000000000:ℝ)) (P:=(1011597020653/1000000000000:ℝ)) (Y:=(441566947/1000000000000:ℝ)) (E:=(5798705303/1000000000000:ℝ)) (C:=(76149230549/1000000000000:ℝ)) (L:=(33624983/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n219015 N d hb hSeed) (n221320 N d hb hSeed) (n219392 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n221395 : subboxRatio N d hb 8 ![14,16,16]≤(202680182569/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1011597020653/1000000000000:ℝ)) (P:=(202680182569/200000000000:ℝ)) (Y:=(156933913/1000000000000:ℝ)) (E:=(268030291/40000000000:ℝ)) (C:=(286108639597/1000000000000:ℝ)) (L:=(11225037/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n221321 N d hb hSeed) (n219474 N d hb hSeed) (n219479 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n221475 : subboxTail N d hb 14 ![16,16,16]≤(40508517/200000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(7752431063/1000000000000:ℝ)) (B:=(40508517/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n219573 N d hb hSeed) (by norm_num)

private theorem n221476 : subboxRatio N d hb 8 ![16,16,16]≤(1015503930333/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(202680182569/200000000000:ℝ)) (P:=(1015503930333/1000000000000:ℝ)) (Y:=(40508517/200000000000:ℝ)) (E:=(7752431063/1000000000000:ℝ)) (C:=(296728648469/1000000000000:ℝ)) (L:=(60100187/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n221395 N d hb hSeed) (n221475 N d hb hSeed) (n219573 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n221484 : subboxTail N d hb 8 ![16,16,16]≤(3876215531/500000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1015503930333/1000000000000:ℝ)) (E:=(3876215531/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n221476 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n225270 : subboxRatio N d hb 8 ![16,16,16]≤(1015523202601/1000000000000:ℝ) :=
  ratio_final_sharp N d hb ![16,16,16] (m:=7) (n:=8) (P:=(1015523202601/1000000000000:ℝ)) (Y:=(3876215531/500000000000:ℝ)) (E:=(1492310511/100000000000:ℝ)) (C:=(5304320051/1000000000000:ℝ)) (L:=(328971/8000000000:ℝ)) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n221484 N d hb hSeed) (n219561 N d hb hSeed) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem wide4_ratio : subboxRatio N d hb 8 ![16,16,16]≤(1015523202601/1000000000000:ℝ) :=
  n225270 N d hb hSeed

end TruthMines.Results.YangMills4DMassGap.SubboxThreshold
