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
  (hSeed:subboxRatio N d hb 4 ![8,8,8]≤(255816634887/250000000000:ℝ))

include hSeed
private theorem n1 : subboxTail N d hb 4 ![8,8,8]≤(5817422283/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,8] (t:=4) (P:=(255816634887/250000000000:ℝ)) (E:=(5817422283/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2 : subboxTail N d hb 5 ![8,8,8]≤(152848339/40000000000:ℝ) :=
  tail_R1 N d hb ![8,8,8] (s:=4) (t:=5) (Y:=(5817422283/500000000000:ℝ)) (B:=(152848339/40000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1 N d hb hSeed) (by norm_num)

private theorem n3 : subboxRatio N d hb 5 ![8,8,8]≤(201531403717/200000000000:ℝ) :=
  ratio_from_tail N d hb ![8,8,8] (t:=5) (Y:=(152848339/40000000000:ℝ)) (P:=(201531403717/200000000000:ℝ)) (n2 N d hb hSeed) (by norm_num)

private theorem n86 : subboxTail N d hb 8 ![8,8,8]≤(135369609/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,8] (s:=4) (t:=8) (Y:=(5817422283/500000000000:ℝ)) (B:=(135369609/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1 N d hb hSeed) (by norm_num)

private theorem n87 : subboxRatio N d hb 4 ![8,8,10]≤(514663195529/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![4,8,8]) (c₂:=![8,8,8])
    (A:=(255816634887/250000000000:ℝ)) (P:=(514663195529/500000000000:ℝ)) (Y:=(135369609/1000000000000:ℝ)) (E:=(5817422283/500000000000:ℝ)) (C:=(53932468527/500000000000:ℝ)) (L:=(7300817/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hSeed) (n86 N d hb hSeed) (n1 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n88 : subboxTail N d hb 4 ![8,8,10]≤(14666349609/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=4) (P:=(514663195529/500000000000:ℝ)) (E:=(14666349609/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n87 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n91 : subboxTail N d hb 8 ![8,8,10]≤(215101811/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=4) (t:=8) (Y:=(14666349609/1000000000000:ℝ)) (B:=(215101811/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n88 N d hb hSeed) (by norm_num)

private theorem n92 : subboxRatio N d hb 5 ![8,8,10]≤(252456392851/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(201531403717/200000000000:ℝ)) (P:=(252456392851/250000000000:ℝ)) (Y:=(215101811/1000000000000:ℝ)) (E:=(14666349609/1000000000000:ℝ)) (C:=(12110470519/100000000000:ℝ)) (L:=(26049841/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n91 N d hb hSeed) (n88 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n94 : subboxTail N d hb 5 ![8,8,10]≤(4912904281/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(252456392851/250000000000:ℝ)) (E:=(4912904281/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n92 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n273 : subboxTail N d hb 8 ![8,8,10]≤(101183871/500000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(4912904281/1000000000000:ℝ)) (B:=(101183871/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n94 N d hb hSeed) (by norm_num)

private theorem n274 : subboxRatio N d hb 4 ![8,10,10]≤(1037028639529/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![4,8,10]) (c₂:=![8,8,10])
    (A:=(514663195529/500000000000:ℝ)) (P:=(1037028639529/1000000000000:ℝ)) (Y:=(101183871/500000000000:ℝ)) (E:=(4912904281/1000000000000:ℝ)) (C:=(119271126761/1000000000000:ℝ)) (L:=(6034157/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n87 N d hb hSeed) (n273 N d hb hSeed) (n94 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n276 : subboxTail N d hb 4 ![8,10,10]≤(18520670459/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=4) (P:=(1037028639529/1000000000000:ℝ)) (E:=(18520670459/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n274 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n279 : subboxTail N d hb 8 ![8,10,10]≤(68603047/200000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=4) (t:=8) (Y:=(18520670459/1000000000000:ℝ)) (B:=(68603047/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n276 N d hb hSeed) (by norm_num)

private theorem n280 : subboxRatio N d hb 5 ![8,10,10]≤(253170949747/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(252456392851/250000000000:ℝ)) (P:=(253170949747/250000000000:ℝ)) (Y:=(68603047/200000000000:ℝ)) (E:=(18520670459/1000000000000:ℝ)) (C:=(68045335071/500000000000:ℝ)) (L:=(46681173/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n92 N d hb hSeed) (n279 N d hb hSeed) (n276 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n283 : subboxTail N d hb 5 ![8,10,10]≤(792769323/125000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(253170949747/250000000000:ℝ)) (E:=(792769323/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n280 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n480 : subboxTail N d hb 8 ![8,10,10]≤(2435953/8000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(792769323/125000000000:ℝ)) (B:=(2435953/8000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n283 N d hb hSeed) (by norm_num)

private theorem n481 : subboxRatio N d hb 5 ![8,10,12]≤(1015232631539/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=12)
    (a:=![8,8,10]) (b:=![8,10,12]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(252456392851/250000000000:ℝ)) (P:=(1015232631539/1000000000000:ℝ)) (Y:=(2435953/8000000000:ℝ)) (E:=(792769323/125000000000:ℝ)) (C:=(8724880019/500000000000:ℝ)) (L:=(5313349/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n92 N d hb hSeed) (n480 N d hb hSeed) (n283 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n572 : subboxRatio N d hb 4 ![10,10,10]≤(1046854308459/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=4) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![4,10,10]) (c₂:=![8,10,10])
    (A:=(1037028639529/1000000000000:ℝ)) (P:=(1046854308459/1000000000000:ℝ)) (Y:=(2435953/8000000000:ℝ)) (E:=(792769323/125000000000:ℝ)) (C:=(132097539861/1000000000000:ℝ)) (L:=(10055731/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n274 N d hb hSeed) (n480 N d hb hSeed) (n283 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n575 : subboxTail N d hb 4 ![10,10,10]≤(5860006481/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=4) (P:=(1046854308459/1000000000000:ℝ)) (E:=(5860006481/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n572 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n578 : subboxTail N d hb 8 ![10,10,10]≤(8584919/15625000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=4) (t:=8) (Y:=(5860006481/250000000000:ℝ)) (B:=(8584919/15625000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n575 N d hb hSeed) (by norm_num)

private theorem n579 : subboxRatio N d hb 5 ![10,10,10]≤(1016492047837/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=4) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(253170949747/250000000000:ℝ)) (P:=(1016492047837/1000000000000:ℝ)) (Y:=(8584919/15625000000:ℝ)) (E:=(5860006481/250000000000:ℝ)) (C:=(15310135843/100000000000:ℝ)) (L:=(5257451/62500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n280 N d hb hSeed) (n578 N d hb hSeed) (n575 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n583 : subboxTail N d hb 5 ![10,10,10]≤(8246584699/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1016492047837/1000000000000:ℝ)) (E:=(8246584699/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n579 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n584 : subboxTail N d hb 6 ![10,10,10]≤(3158849601/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=6) (Y:=(8246584699/1000000000000:ℝ)) (B:=(3158849601/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n583 N d hb hSeed) (by norm_num)

private theorem n585 : subboxRatio N d hb 6 ![10,10,10]≤(1006327677533/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=6) (Y:=(3158849601/1000000000000:ℝ)) (P:=(1006327677533/1000000000000:ℝ)) (n584 N d hb hSeed) (by norm_num)

private theorem n587 : subboxTail N d hb 7 ![10,10,10]≤(1209995551/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(8246584699/1000000000000:ℝ)) (B:=(1209995551/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n583 N d hb hSeed) (by norm_num)

private theorem n588 : subboxRatio N d hb 7 ![10,10,10]≤(125302681899/125000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(1209995551/1000000000000:ℝ)) (P:=(125302681899/125000000000:ℝ)) (n587 N d hb hSeed) (by norm_num)

private theorem n1005 : subboxTail N d hb 8 ![10,10,10]≤(463488111/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(8246584699/1000000000000:ℝ)) (B:=(463488111/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n583 N d hb hSeed) (by norm_num)

private theorem n1006 : subboxRatio N d hb 5 ![10,10,12]≤(127473038591/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=12)
    (a:=![8,10,10]) (b:=![10,10,12]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(253170949747/250000000000:ℝ)) (P:=(127473038591/125000000000:ℝ)) (Y:=(463488111/1000000000000:ℝ)) (E:=(8246584699/1000000000000:ℝ)) (C:=(5382193509/250000000000:ℝ)) (L:=(997833/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n280 N d hb hSeed) (n1005 N d hb hSeed) (n583 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n1009 : subboxTail N d hb 5 ![10,10,12]≤(2473280637/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=5) (P:=(127473038591/125000000000:ℝ)) (E:=(2473280637/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n1006 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n1014 : subboxTail N d hb 10 ![10,10,12]≤(48936937/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=5) (t:=10) (Y:=(2473280637/250000000000:ℝ)) (B:=(48936937/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1009 N d hb hSeed) (by norm_num)

private theorem n1015 : subboxRatio N d hb 6 ![10,10,12]≤(1007700787503/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1006327677533/1000000000000:ℝ)) (P:=(1007700787503/1000000000000:ℝ)) (Y:=(48936937/500000000000:ℝ)) (E:=(2473280637/250000000000:ℝ)) (C:=(31561915417/200000000000:ℝ)) (L:=(7722717/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n585 N d hb hSeed) (n1014 N d hb hSeed) (n1009 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n1017 : subboxTail N d hb 6 ![10,10,12]≤(1925225419/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=6) (P:=(1007700787503/1000000000000:ℝ)) (E:=(1925225419/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n1015 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n1018 : subboxTail N d hb 7 ![10,10,12]≤(381098163/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=7) (Y:=(1925225419/500000000000:ℝ)) (B:=(381098163/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1017 N d hb hSeed) (by norm_num)

private theorem n1019 : subboxRatio N d hb 7 ![10,10,12]≤(1003051109077/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=7) (Y:=(381098163/250000000000:ℝ)) (P:=(1003051109077/1000000000000:ℝ)) (n1018 N d hb hSeed) (by norm_num)

private theorem n1021 : subboxTail N d hb 8 ![10,10,12]≤(603506721/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=8) (Y:=(1925225419/500000000000:ℝ)) (B:=(603506721/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1017 N d hb hSeed) (by norm_num)

private theorem n1022 : subboxRatio N d hb 8 ![10,10,12]≤(1001207377663/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(603506721/1000000000000:ℝ)) (P:=(1001207377663/1000000000000:ℝ)) (n1021 N d hb hSeed) (by norm_num)

private theorem n1024 : subboxTail N d hb 9 ![10,10,12]≤(11946409/50000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=9) (Y:=(1925225419/500000000000:ℝ)) (B:=(11946409/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1017 N d hb hSeed) (by norm_num)

private theorem n1353 : subboxTail N d hb 10 ![10,10,12]≤(18918323/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=6) (t:=10) (Y:=(1925225419/500000000000:ℝ)) (B:=(18918323/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1017 N d hb hSeed) (by norm_num)

private theorem n1354 : subboxRatio N d hb 6 ![10,10,14]≤(504500603093/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=9) (n:=10) (v:=14)
    (a:=![10,10,10]) (b:=![10,10,14]) (c₁:=![6,10,10]) (c₂:=![10,10,12])
    (A:=(1006327677533/1000000000000:ℝ)) (P:=(504500603093/500000000000:ℝ)) (Y:=(18918323/200000000000:ℝ)) (E:=(11946409/50000000000:ℝ)) (C:=(24566374149/1000000000000:ℝ)) (L:=(2323773/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n585 N d hb hSeed) (n1353 N d hb hSeed) (n1024 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n1357 : subboxTail N d hb 6 ![10,10,14]≤(4500694259/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=6) (P:=(504500603093/500000000000:ℝ)) (E:=(4500694259/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n1354 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n1361 : subboxTail N d hb 10 ![10,10,14]≤(122687181/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=6) (t:=10) (Y:=(4500694259/1000000000000:ℝ)) (B:=(122687181/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1357 N d hb hSeed) (by norm_num)

private theorem n1362 : subboxRatio N d hb 7 ![10,10,14]≤(1003560670771/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=10) (v:=14)
    (a:=![10,10,10]) (b:=![10,10,14]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(125302681899/125000000000:ℝ)) (P:=(1003560670771/1000000000000:ℝ)) (Y:=(122687181/1000000000000:ℝ)) (E:=(4500694259/1000000000000:ℝ)) (C:=(13629806197/500000000000:ℝ)) (L:=(836101/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n588 N d hb hSeed) (n1361 N d hb hSeed) (n1357 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n1365 : subboxTail N d hb 7 ![10,10,14]≤(1780341029/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=7) (P:=(1003560670771/1000000000000:ℝ)) (E:=(1780341029/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n1362 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n1455 : subboxRatio N d hb 5 ![10,12,12]≤(511923361563/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=8) (v:=12)
    (a:=![8,10,12]) (b:=![10,12,12]) (c₁:=![5,10,12]) (c₂:=![10,10,12])
    (A:=(1015232631539/1000000000000:ℝ)) (P:=(511923361563/500000000000:ℝ)) (Y:=(603506721/1000000000000:ℝ)) (E:=(1925225419/500000000000:ℝ)) (C:=(6141593461/250000000000:ℝ)) (L:=(14825971/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n481 N d hb hSeed) (n1021 N d hb hSeed) (n1017 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n1460 : subboxTail N d hb 5 ![10,12,12]≤(11925057149/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=5) (P:=(511923361563/500000000000:ℝ)) (E:=(11925057149/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n1455 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n1465 : subboxTail N d hb 10 ![10,12,12]≤(142206989/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=5) (t:=10) (Y:=(11925057149/1000000000000:ℝ)) (B:=(142206989/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1460 N d hb hSeed) (by norm_num)

private theorem n1466 : subboxRatio N d hb 6 ![10,12,12]≤(6308724161/6250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1007700787503/1000000000000:ℝ)) (P:=(6308724161/6250000000:ℝ)) (Y:=(142206989/1000000000000:ℝ)) (E:=(11925057149/1000000000000:ℝ)) (C:=(170052957261/1000000000000:ℝ)) (L:=(24182719/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1015 N d hb hSeed) (n1465 N d hb hSeed) (n1460 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n1470 : subboxTail N d hb 6 ![10,12,12]≤(4698036571/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=6) (P:=(6308724161/6250000000:ℝ)) (E:=(4698036571/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n1466 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n1471 : subboxTail N d hb 7 ![10,12,12]≤(1922659857/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=7) (Y:=(4698036571/1000000000000:ℝ)) (B:=(1922659857/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1470 N d hb hSeed) (by norm_num)

private theorem n1472 : subboxRatio N d hb 7 ![10,12,12]≤(200769803267/200000000000:ℝ) :=
  ratio_from_tail N d hb ![10,12,12] (t:=7) (Y:=(1922659857/1000000000000:ℝ)) (P:=(200769803267/200000000000:ℝ)) (n1471 N d hb hSeed) (by norm_num)

private theorem n1474 : subboxTail N d hb 8 ![10,12,12]≤(157368759/200000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=8) (Y:=(4698036571/1000000000000:ℝ)) (B:=(157368759/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1470 N d hb hSeed) (by norm_num)

private theorem n1475 : subboxRatio N d hb 8 ![10,12,12]≤(500787153357/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,12,12] (t:=8) (Y:=(157368759/200000000000:ℝ)) (P:=(500787153357/500000000000:ℝ)) (n1474 N d hb hSeed) (by norm_num)

private theorem n1826 : subboxTail N d hb 10 ![10,10,14]≤(118072139/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=7) (t:=10) (Y:=(1780341029/1000000000000:ℝ)) (B:=(118072139/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1365 N d hb hSeed) (by norm_num)

private theorem n1827 : subboxRatio N d hb 7 ![10,10,16]≤(1004066275013/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=10) (v:=16)
    (a:=![10,10,10]) (b:=![10,10,16]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(125302681899/125000000000:ℝ)) (P:=(1004066275013/1000000000000:ℝ)) (Y:=(118072139/1000000000000:ℝ)) (E:=(1780341029/1000000000000:ℝ)) (C:=(2199168293/500000000000:ℝ)) (L:=(519321/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n588 N d hb hSeed) (n1826 N d hb hSeed) (n1365 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n1831 : subboxTail N d hb 7 ![10,10,16]≤(2033145911/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=7) (P:=(1004066275013/1000000000000:ℝ)) (E:=(2033145911/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n1827 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n1836 : subboxTail N d hb 12 ![10,10,16]≤(75907/3125000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=7) (t:=12) (Y:=(2033145911/1000000000000:ℝ)) (B:=(75907/3125000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1831 N d hb hSeed) (by norm_num)

private theorem n1837 : subboxRatio N d hb 8 ![10,10,16]≤(31301309231/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1001207377663/1000000000000:ℝ)) (P:=(31301309231/31250000000:ℝ)) (Y:=(75907/3125000000:ℝ)) (E:=(2033145911/1000000000000:ℝ)) (C:=(28960803491/1000000000000:ℝ)) (L:=(87933/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1022 N d hb hSeed) (n1836 N d hb hSeed) (n1831 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n1840 : subboxTail N d hb 8 ![10,10,16]≤(3283793/4000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(31301309231/31250000000:ℝ)) (E:=(3283793/4000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n1837 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n1944 : subboxTail N d hb 10 ![10,12,12]≤(16472923/125000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=6) (t:=10) (Y:=(4698036571/1000000000000:ℝ)) (B:=(16472923/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1470 N d hb hSeed) (by norm_num)

private theorem n1945 : subboxRatio N d hb 6 ![10,12,14]≤(202196087637/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,10,12]) (b:=![10,12,14]) (c₁:=![6,10,12]) (c₂:=![10,12,12])
    (A:=(1007700787503/1000000000000:ℝ)) (P:=(202196087637/200000000000:ℝ)) (Y:=(16472923/125000000000:ℝ)) (E:=(4698036571/1000000000000:ℝ)) (C:=(7012684023/250000000000:ℝ)) (L:=(184831/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1015 N d hb hSeed) (n1944 N d hb hSeed) (n1470 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n1948 : subboxTail N d hb 6 ![10,12,14]≤(343149037/62500000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,14] (t:=6) (P:=(202196087637/200000000000:ℝ)) (E:=(343149037/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n1945 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n1952 : subboxTail N d hb 10 ![10,12,14]≤(42718037/250000000000:ℝ) :=
  tail_R1 N d hb ![10,12,14] (s:=6) (t:=10) (Y:=(343149037/62500000000:ℝ)) (B:=(42718037/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1948 N d hb hSeed) (by norm_num)

private theorem n1953 : subboxRatio N d hb 7 ![10,12,14]≤(502254533763/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=10) (v:=14)
    (a:=![10,10,12]) (b:=![10,12,14]) (c₁:=![7,10,12]) (c₂:=![10,12,14])
    (A:=(1003051109077/1000000000000:ℝ)) (P:=(502254533763/500000000000:ℝ)) (Y:=(42718037/250000000000:ℝ)) (E:=(343149037/62500000000:ℝ)) (C:=(31122072623/1000000000000:ℝ)) (L:=(1063579/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1019 N d hb hSeed) (n1952 N d hb hSeed) (n1948 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n1956 : subboxTail N d hb 7 ![10,12,14]≤(2254545223/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,14] (t:=7) (P:=(502254533763/500000000000:ℝ)) (E:=(2254545223/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n1953 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2046 : subboxRatio N d hb 5 ![12,12,12]≤(514411924443/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=6) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![5,12,12]) (c₂:=![10,12,12])
    (A:=(511923361563/500000000000:ℝ)) (P:=(514411924443/500000000000:ℝ)) (Y:=(16472923/125000000000:ℝ)) (E:=(4698036571/1000000000000:ℝ)) (C:=(167483539763/1000000000000:ℝ)) (L:=(22071547/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1455 N d hb hSeed) (n1944 N d hb hSeed) (n1470 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2052 : subboxTail N d hb 5 ![12,12,12]≤(1801864887/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=5) (P:=(514411924443/500000000000:ℝ)) (E:=(1801864887/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n2046 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2057 : subboxTail N d hb 10 ![12,12,12]≤(207789893/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=5) (t:=10) (Y:=(1801864887/125000000000:ℝ)) (B:=(207789893/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2052 N d hb hSeed) (by norm_num)

private theorem n2058 : subboxRatio N d hb 6 ![12,12,12]≤(1011499215477/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=5) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(6308724161/6250000000:ℝ)) (P:=(1011499215477/1000000000000:ℝ)) (Y:=(207789893/1000000000000:ℝ)) (E:=(1801864887/125000000000:ℝ)) (C:=(183453027849/1000000000000:ℝ)) (L:=(7623937/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1466 N d hb hSeed) (n2057 N d hb hSeed) (n2052 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2064 : subboxTail N d hb 6 ![12,12,12]≤(2874898911/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=6) (P:=(1011499215477/1000000000000:ℝ)) (E:=(2874898911/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n2058 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2068 : subboxTail N d hb 8 ![12,12,12]≤(1030077969/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=8) (Y:=(2874898911/500000000000:ℝ)) (B:=(1030077969/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2064 N d hb hSeed) (by norm_num)

private theorem n2069 : subboxRatio N d hb 8 ![12,12,12]≤(1002061216999/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(1030077969/1000000000000:ℝ)) (P:=(1002061216999/1000000000000:ℝ)) (n2068 N d hb hSeed) (by norm_num)

private theorem n2315 : subboxTail N d hb 10 ![10,12,14]≤(82722881/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,14] (s:=7) (t:=10) (Y:=(2254545223/1000000000000:ℝ)) (B:=(82722881/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1956 N d hb hSeed) (by norm_num)

private theorem n2316 : subboxRatio N d hb 7 ![10,12,16]≤(2010302731/2000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=10) (v:=16)
    (a:=![10,10,12]) (b:=![10,12,16]) (c₁:=![7,10,12]) (c₂:=![10,12,14])
    (A:=(1003051109077/1000000000000:ℝ)) (P:=(2010302731/2000000000:ℝ)) (Y:=(82722881/500000000000:ℝ)) (E:=(2254545223/1000000000000:ℝ)) (C:=(5385095279/1000000000000:ℝ)) (L:=(890941/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1019 N d hb hSeed) (n2315 N d hb hSeed) (n1956 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2320 : subboxTail N d hb 7 ![10,12,16]≤(1287849919/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,16] (t:=7) (P:=(2010302731/2000000000:ℝ)) (E:=(1287849919/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n2316 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2325 : subboxTail N d hb 12 ![10,12,16]≤(18218169/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,16] (s:=7) (t:=12) (Y:=(1287849919/500000000000:ℝ)) (B:=(18218169/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2320 N d hb hSeed) (by norm_num)

private theorem n2326 : subboxRatio N d hb 8 ![10,12,16]≤(1002147099739/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![10,12,12]) (b:=![10,12,16]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(500787153357/500000000000:ℝ)) (P:=(1002147099739/1000000000000:ℝ)) (Y:=(18218169/500000000000:ℝ)) (E:=(1287849919/500000000000:ℝ)) (C:=(16576070361/500000000000:ℝ)) (L:=(603971/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1475 N d hb hSeed) (n2325 N d hb hSeed) (n2320 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2329 : subboxTail N d hb 8 ![10,12,16]≤(1073551107/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,16] (t:=8) (P:=(1002147099739/1000000000000:ℝ)) (E:=(1073551107/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n2326 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2434 : subboxTail N d hb 12 ![10,12,14]≤(28999251/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,14] (s:=7) (t:=12) (Y:=(2254545223/1000000000000:ℝ)) (B:=(28999251/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1956 N d hb hSeed) (by norm_num)

private theorem n2435 : subboxRatio N d hb 6 ![10,14,14]≤(1012851315779/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=12) (v:=14)
    (a:=![10,12,14]) (b:=![10,14,14]) (c₁:=![6,10,14]) (c₂:=![10,12,14])
    (A:=(202196087637/200000000000:ℝ)) (P:=(1012851315779/1000000000000:ℝ)) (Y:=(28999251/1000000000000:ℝ)) (E:=(2254545223/1000000000000:ℝ)) (C:=(43819875633/250000000000:ℝ)) (L:=(2541487/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1945 N d hb hSeed) (n2434 N d hb hSeed) (n1956 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2440 : subboxTail N d hb 6 ![10,14,14]≤(6425923221/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,14,14] (t:=6) (P:=(1012851315779/1000000000000:ℝ)) (E:=(6425923221/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n2435 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2444 : subboxTail N d hb 10 ![10,14,14]≤(222105453/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,14,14] (s:=6) (t:=10) (Y:=(6425923221/1000000000000:ℝ)) (B:=(222105453/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2440 N d hb hSeed) (by norm_num)

private theorem n2445 : subboxRatio N d hb 7 ![10,14,14]≤(1005293281691/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=10) (v:=14)
    (a:=![10,10,14]) (b:=![10,14,14]) (c₁:=![7,10,14]) (c₂:=![10,14,14])
    (A:=(1003560670771/1000000000000:ℝ)) (P:=(1005293281691/1000000000000:ℝ)) (Y:=(222105453/1000000000000:ℝ)) (E:=(6425923221/1000000000000:ℝ)) (C:=(6912795107/200000000000:ℝ)) (L:=(7676847/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1362 N d hb hSeed) (n2444 N d hb hSeed) (n2440 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2451 : subboxTail N d hb 7 ![10,14,14]≤(529331877/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,14,14] (t:=7) (P:=(1005293281691/1000000000000:ℝ)) (E:=(529331877/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n2445 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2561 : subboxTail N d hb 10 ![12,12,12]≤(184538771/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=6) (t:=10) (Y:=(2874898911/500000000000:ℝ)) (B:=(184538771/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2064 N d hb hSeed) (by norm_num)

private theorem n2562 : subboxRatio N d hb 6 ![12,12,14]≤(12667933141/12500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=6) (n:=10) (v:=14)
    (a:=![10,12,12]) (b:=![12,12,14]) (c₁:=![6,12,12]) (c₂:=![12,12,12])
    (A:=(6308724161/6250000000:ℝ)) (P:=(12667933141/12500000000:ℝ)) (Y:=(184538771/1000000000000:ℝ)) (E:=(2874898911/500000000000:ℝ)) (C:=(8023706951/250000000000:ℝ)) (L:=(296137/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1466 N d hb hSeed) (n2561 N d hb hSeed) (n2064 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2565 : subboxTail N d hb 6 ![12,12,14]≤(671762877/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=6) (P:=(12667933141/12500000000:ℝ)) (E:=(671762877/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n2562 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2569 : subboxTail N d hb 10 ![12,12,14]≤(119581319/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=6) (t:=10) (Y:=(671762877/100000000000:ℝ)) (B:=(119581319/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2565 N d hb hSeed) (by norm_num)

private theorem n2570 : subboxRatio N d hb 7 ![12,12,14]≤(1005720853867/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=10) (v:=14)
    (a:=![10,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(200769803267/200000000000:ℝ)) (P:=(1005720853867/1000000000000:ℝ)) (Y:=(119581319/500000000000:ℝ)) (E:=(671762877/100000000000:ℝ)) (C:=(17801120469/500000000000:ℝ)) (L:=(340589/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1472 N d hb hSeed) (n2569 N d hb hSeed) (n2565 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2573 : subboxTail N d hb 7 ![12,12,14]≤(2860450339/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=7) (P:=(1005720853867/1000000000000:ℝ)) (E:=(2860450339/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n2570 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2574 : subboxTail N d hb 8 ![12,12,14]≤(619495141/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=7) (t:=8) (Y:=(2860450339/1000000000000:ℝ)) (B:=(619495141/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2573 N d hb hSeed) (by norm_num)

private theorem n2575 : subboxRatio N d hb 8 ![12,12,14]≤(1002479515661/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,14] (t:=8) (Y:=(619495141/500000000000:ℝ)) (P:=(1002479515661/1000000000000:ℝ)) (n2574 N d hb hSeed) (by norm_num)

private theorem n2832 : subboxTail N d hb 10 ![10,14,14]≤(104018379/500000000000:ℝ) :=
  tail_R1 N d hb ![10,14,14] (s:=7) (t:=10) (Y:=(529331877/200000000000:ℝ)) (B:=(104018379/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2451 N d hb hSeed) (by norm_num)

private theorem n2833 : subboxRatio N d hb 7 ![10,14,16]≤(503018320451/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=10) (v:=16)
    (a:=![10,10,14]) (b:=![10,14,16]) (c₁:=![7,10,14]) (c₂:=![10,14,14])
    (A:=(1003560670771/1000000000000:ℝ)) (P:=(503018320451/500000000000:ℝ)) (Y:=(104018379/500000000000:ℝ)) (E:=(529331877/200000000000:ℝ)) (C:=(3089257097/500000000000:ℝ)) (L:=(642679/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1362 N d hb hSeed) (n2832 N d hb hSeed) (n2451 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2960 : subboxTail N d hb 10 ![12,12,14]≤(4649057/20000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=7) (t:=10) (Y:=(2860450339/1000000000000:ℝ)) (B:=(4649057/20000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2573 N d hb hSeed) (by norm_num)

private theorem n2961 : subboxRatio N d hb 7 ![12,12,16]≤(1006538232293/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=10) (v:=16)
    (a:=![10,12,12]) (b:=![12,12,16]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(200769803267/200000000000:ℝ)) (P:=(1006538232293/1000000000000:ℝ)) (Y:=(4649057/20000000000:ℝ)) (E:=(2860450339/1000000000000:ℝ)) (C:=(1320781331/200000000000:ℝ)) (L:=(191887/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1472 N d hb hSeed) (n2960 N d hb hSeed) (n2573 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2965 : subboxTail N d hb 7 ![12,12,16]≤(653830217/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=7) (P:=(1006538232293/1000000000000:ℝ)) (E:=(653830217/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n2961 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n2970 : subboxTail N d hb 12 ![12,12,16]≤(54831663/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=7) (t:=12) (Y:=(653830217/200000000000:ℝ)) (B:=(54831663/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2965 N d hb hSeed) (by norm_num)

private theorem n2971 : subboxRatio N d hb 8 ![12,12,16]≤(1002820454617/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1002061216999/1000000000000:ℝ)) (P:=(1002820454617/1000000000000:ℝ)) (Y:=(54831663/1000000000000:ℝ)) (E:=(653830217/200000000000:ℝ)) (C:=(3799068643/100000000000:ℝ)) (L:=(520773/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n2069 N d hb hSeed) (n2970 N d hb hSeed) (n2965 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n2974 : subboxTail N d hb 8 ![12,12,16]≤(705115057/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1002820454617/1000000000000:ℝ)) (E:=(705115057/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n2971 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3084 : subboxRatio N d hb 6 ![12,14,14]≤(1015728451467/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=10) (v:=14)
    (a:=![10,12,14]) (b:=![12,14,14]) (c₁:=![6,12,14]) (c₂:=![12,12,14])
    (A:=(202196087637/200000000000:ℝ)) (P:=(1015728451467/1000000000000:ℝ)) (Y:=(4649057/20000000000:ℝ)) (E:=(2860450339/1000000000000:ℝ)) (C:=(17599646911/500000000000:ℝ)) (L:=(255693/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1945 N d hb hSeed) (n2960 N d hb hSeed) (n2573 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3090 : subboxTail N d hb 6 ![12,14,14]≤(1572942433/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=6) (P:=(1015728451467/1000000000000:ℝ)) (E:=(1572942433/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3084 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3096 : subboxTail N d hb 12 ![12,14,14]≤(30926849/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=6) (t:=12) (Y:=(1572942433/200000000000:ℝ)) (B:=(30926849/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3090 N d hb hSeed) (by norm_num)

private theorem n3097 : subboxRatio N d hb 7 ![12,14,14]≤(40269510711/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1005720853867/1000000000000:ℝ)) (P:=(40269510711/40000000000:ℝ)) (Y:=(30926849/500000000000:ℝ)) (E:=(1572942433/200000000000:ℝ)) (C:=(198866186451/1000000000000:ℝ)) (L:=(12300609/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n2570 N d hb hSeed) (n3096 N d hb hSeed) (n3090 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3102 : subboxTail N d hb 7 ![12,14,14]≤(842230531/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=7) (P:=(40269510711/40000000000:ℝ)) (E:=(842230531/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3097 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3103 : subboxTail N d hb 8 ![12,14,14]≤(1493741327/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=8) (Y:=(842230531/250000000000:ℝ)) (B:=(1493741327/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3102 N d hb hSeed) (by norm_num)

private theorem n3104 : subboxRatio N d hb 8 ![12,14,14]≤(501494856959/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,14,14] (t:=8) (Y:=(1493741327/1000000000000:ℝ)) (P:=(501494856959/500000000000:ℝ)) (n3103 N d hb hSeed) (by norm_num)

private theorem n3368 : subboxTail N d hb 10 ![12,14,14]≤(293659629/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=10) (Y:=(842230531/250000000000:ℝ)) (B:=(293659629/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3102 N d hb hSeed) (by norm_num)

private theorem n3369 : subboxRatio N d hb 7 ![12,14,16]≤(1007695304417/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=10) (v:=16)
    (a:=![10,12,14]) (b:=![12,14,16]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(502254533763/500000000000:ℝ)) (P:=(1007695304417/1000000000000:ℝ)) (Y:=(293659629/1000000000000:ℝ)) (E:=(842230531/250000000000:ℝ)) (C:=(1899531747/250000000000:ℝ)) (L:=(2231263/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n1953 N d hb hSeed) (n3368 N d hb hSeed) (n3102 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3373 : subboxTail N d hb 7 ![12,14,16]≤(3847709173/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=7) (P:=(1007695304417/1000000000000:ℝ)) (E:=(3847709173/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3369 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3378 : subboxTail N d hb 12 ![12,14,16]≤(72501451/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=7) (t:=12) (Y:=(3847709173/1000000000000:ℝ)) (B:=(72501451/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3373 N d hb hSeed) (by norm_num)

private theorem n3379 : subboxRatio N d hb 8 ![12,14,16]≤(200680268479/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1002479515661/1000000000000:ℝ)) (P:=(200680268479/200000000000:ℝ)) (Y:=(72501451/1000000000000:ℝ)) (E:=(3847709173/1000000000000:ℝ)) (C:=(41698032907/1000000000000:ℝ)) (L:=(3023167/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n2575 N d hb hSeed) (n3378 N d hb hSeed) (n3373 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3382 : subboxTail N d hb 8 ![12,14,16]≤(1700676117/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(200680268479/200000000000:ℝ)) (E:=(1700676117/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3379 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3490 : subboxTail N d hb 12 ![12,14,14]≤(28865767/500000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=7) (t:=12) (Y:=(842230531/250000000000:ℝ)) (B:=(28865767/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3102 N d hb hSeed) (by norm_num)

private theorem n3491 : subboxRatio N d hb 6 ![14,14,14]≤(1018430839463/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=6) (m:=7) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![6,14,14]) (c₂:=![12,14,14])
    (A:=(1015728451467/1000000000000:ℝ)) (P:=(1018430839463/1000000000000:ℝ)) (Y:=(28865767/500000000000:ℝ)) (E:=(842230531/250000000000:ℝ)) (C:=(49148340551/250000000000:ℝ)) (L:=(2837409/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3084 N d hb hSeed) (n3490 N d hb hSeed) (n3102 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3499 : subboxTail N d hb 6 ![14,14,14]≤(368648099/40000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=6) (P:=(1018430839463/1000000000000:ℝ)) (E:=(368648099/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3491 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3505 : subboxTail N d hb 12 ![14,14,14]≤(84938389/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=6) (t:=12) (Y:=(368648099/40000000000:ℝ)) (B:=(84938389/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3499 N d hb hSeed) (by norm_num)

private theorem n3506 : subboxRatio N d hb 7 ![14,14,14]≤(503973529797/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=6) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(40269510711/40000000000:ℝ)) (P:=(503973529797/500000000000:ℝ)) (Y:=(84938389/1000000000000:ℝ)) (E:=(368648099/40000000000:ℝ)) (C:=(2096608477/10000000000:ℝ)) (L:=(8904127/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3097 N d hb hSeed) (n3505 N d hb hSeed) (n3499 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3514 : subboxTail N d hb 7 ![14,14,14]≤(3973592537/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=7) (P:=(503973529797/500000000000:ℝ)) (E:=(3973592537/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3506 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3637 : subboxTail N d hb 10 ![12,14,16]≤(345363961/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=10) (Y:=(1700676117/1000000000000:ℝ)) (B:=(345363961/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3382 N d hb hSeed) (by norm_num)

private theorem n3638 : subboxRatio N d hb 7 ![12,16,16]≤(1008809197421/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=16)
    (a:=![10,12,16]) (b:=![12,16,16]) (c₁:=![7,12,16]) (c₂:=![12,14,16])
    (A:=(2010302731/2000000000:ℝ)) (P:=(1008809197421/1000000000000:ℝ)) (Y:=(345363961/1000000000000:ℝ)) (E:=(1700676117/1000000000000:ℝ)) (C:=(4187320619/500000000000:ℝ)) (L:=(2892299/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n2316 N d hb hSeed) (n3637 N d hb hSeed) (n3382 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3645 : subboxTail N d hb 7 ![12,16,16]≤(2202342083/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,16,16] (t:=7) (P:=(1008809197421/1000000000000:ℝ)) (E:=(2202342083/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3638 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3650 : subboxTail N d hb 12 ![12,16,16]≤(91410641/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,16,16] (s:=7) (t:=12) (Y:=(2202342083/500000000000:ℝ)) (B:=(91410641/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3645 N d hb hSeed) (by norm_num)

private theorem n3651 : subboxRatio N d hb 8 ![12,16,16]≤(250970145087/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,16]) (b:=![12,16,16]) (c₁:=![8,12,16]) (c₂:=![12,16,16])
    (A:=(1002820454617/1000000000000:ℝ)) (P:=(250970145087/250000000000:ℝ)) (Y:=(91410641/1000000000000:ℝ)) (E:=(2202342083/500000000000:ℝ)) (C:=(4504697007/100000000000:ℝ)) (L:=(1029443/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n2971 N d hb hSeed) (n3650 N d hb hSeed) (n3645 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3787 : subboxTail N d hb 10 ![14,14,14]≤(46469919/125000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=7) (t:=10) (Y:=(3973592537/1000000000000:ℝ)) (B:=(46469919/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3514 N d hb hSeed) (by norm_num)

private theorem n3788 : subboxRatio N d hb 7 ![14,14,16]≤(1009079334207/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=10) (v:=16)
    (a:=![10,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1005293281691/1000000000000:ℝ)) (P:=(1009079334207/1000000000000:ℝ)) (Y:=(46469919/125000000000:ℝ)) (E:=(3973592537/1000000000000:ℝ)) (C:=(875300431/100000000000:ℝ)) (L:=(3254011/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n2445 N d hb hSeed) (n3787 N d hb hSeed) (n3514 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3792 : subboxTail N d hb 7 ![14,14,16]≤(567470083/125000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(1009079334207/1000000000000:ℝ)) (E:=(567470083/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3788 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3797 : subboxTail N d hb 12 ![14,14,16]≤(24067173/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=12) (Y:=(567470083/125000000000:ℝ)) (B:=(24067173/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3792 N d hb hSeed) (by norm_num)

private theorem n3798 : subboxRatio N d hb 8 ![14,14,16]≤(1004112712207/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(501494856959/500000000000:ℝ)) (P:=(1004112712207/1000000000000:ℝ)) (Y:=(24067173/250000000000:ℝ)) (E:=(567470083/125000000000:ℝ)) (C:=(22915624397/500000000000:ℝ)) (L:=(2206057/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3104 N d hb hSeed) (n3797 N d hb hSeed) (n3792 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3801 : subboxTail N d hb 8 ![14,14,16]≤(321307/156250000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1004112712207/1000000000000:ℝ)) (E:=(321307/156250000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3798 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3929 : subboxTail N d hb 10 ![14,14,16]≤(437900259/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=10) (Y:=(321307/156250000:ℝ)) (B:=(437900259/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3801 N d hb hSeed) (by norm_num)

private theorem n3930 : subboxRatio N d hb 7 ![14,16,16]≤(63148708961/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=16)
    (a:=![10,14,16]) (b:=![14,16,16]) (c₁:=![7,14,16]) (c₂:=![14,14,16])
    (A:=(503018320451/500000000000:ℝ)) (P:=(63148708961/62500000000:ℝ)) (Y:=(437900259/1000000000000:ℝ)) (E:=(321307/156250000:ℝ)) (C:=(1207077447/125000000000:ℝ)) (L:=(1057159/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n2833 N d hb hSeed) (n3929 N d hb hSeed) (n3801 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3937 : subboxTail N d hb 7 ![14,16,16]≤(1297452867/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=7) (P:=(63148708961/62500000000:ℝ)) (E:=(1297452867/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3930 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n3942 : subboxTail N d hb 12 ![14,16,16]≤(121092431/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=7) (t:=12) (Y:=(1297452867/250000000000:ℝ)) (B:=(121092431/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3937 N d hb hSeed) (by norm_num)

private theorem n3943 : subboxRatio N d hb 8 ![14,16,16]≤(1004693865677/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(200680268479/200000000000:ℝ)) (P:=(1004693865677/1000000000000:ℝ)) (Y:=(121092431/1000000000000:ℝ)) (E:=(1297452867/250000000000:ℝ)) (C:=(12368366391/250000000000:ℝ)) (L:=(2995431/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3379 N d hb hSeed) (n3942 N d hb hSeed) (n3937 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n3950 : subboxTail N d hb 8 ![14,16,16]≤(1173472883/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1004693865677/1000000000000:ℝ)) (E:=(1173472883/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n3943 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n4076 : subboxTail N d hb 14 ![14,16,16]≤(25025361/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(1173472883/500000000000:ℝ)) (B:=(25025361/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3950 N d hb hSeed) (by norm_num)

private theorem n4077 : subboxRatio N d hb 7 ![16,16,16]≤(126486780177/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![7,16,16]) (c₂:=![14,16,16])
    (A:=(63148708961/62500000000:ℝ)) (P:=(126486780177/125000000000:ℝ)) (Y:=(25025361/1000000000000:ℝ)) (E:=(1173472883/500000000000:ℝ)) (C:=(44020580103/200000000000:ℝ)) (L:=(2754077/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3930 N d hb hSeed) (n4076 N d hb hSeed) (n3950 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n4085 : subboxTail N d hb 7 ![16,16,16]≤(5947331063/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=7) (P:=(126486780177/125000000000:ℝ)) (E:=(5947331063/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n4077 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n4090 : subboxTail N d hb 12 ![16,16,16]≤(152950957/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=7) (t:=12) (Y:=(5947331063/1000000000000:ℝ)) (B:=(152950957/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n4085 N d hb hSeed) (by norm_num)

private theorem n4091 : subboxRatio N d hb 8 ![16,16,16]≤(1005374222731/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(250970145087/250000000000:ℝ)) (P:=(1005374222731/1000000000000:ℝ)) (Y:=(152950957/1000000000000:ℝ)) (E:=(5947331063/1000000000000:ℝ)) (C:=(26739548609/500000000000:ℝ)) (L:=(8179679/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3651 N d hb hSeed) (n4090 N d hb hSeed) (n4085 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n4102 : subboxTail N d hb 8 ![16,16,16]≤(2687130769/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1005374222731/1000000000000:ℝ)) (E:=(2687130769/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n4091 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n4236 : subboxRatio N d hb 5 ![8,8,10]≤(201962286567/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(201531403717/200000000000:ℝ)) (P:=(201962286567/200000000000:ℝ)) (Y:=(101183871/500000000000:ℝ)) (E:=(4912904281/1000000000000:ℝ)) (C:=(119271126761/1000000000000:ℝ)) (L:=(6034157/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n273 N d hb hSeed) (n94 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n4238 : subboxTail N d hb 5 ![8,8,10]≤(981166897/200000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(201962286567/200000000000:ℝ)) (E:=(981166897/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n4236 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n4402 : subboxRatio N d hb 5 ![8,10,10]≤(202524774187/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(201962286567/200000000000:ℝ)) (P:=(202524774187/200000000000:ℝ)) (Y:=(2435953/8000000000:ℝ)) (E:=(792769323/125000000000:ℝ)) (C:=(132097539861/1000000000000:ℝ)) (L:=(10055731/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n4236 N d hb hSeed) (n480 N d hb hSeed) (n283 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n4405 : subboxTail N d hb 5 ![8,10,10]≤(6312186959/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(202524774187/200000000000:ℝ)) (E:=(6312186959/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n4402 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n4675 : subboxRatio N d hb 5 ![10,10,10]≤(101632409537/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(202524774187/200000000000:ℝ)) (P:=(101632409537/100000000000:ℝ)) (Y:=(463488111/1000000000000:ℝ)) (E:=(8246584699/1000000000000:ℝ)) (C:=(5869074753/40000000000:ℝ)) (L:=(68006159/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n4402 N d hb hSeed) (n1005 N d hb hSeed) (n583 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n4679 : subboxTail N d hb 5 ![10,10,10]≤(4081295753/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(101632409537/100000000000:ℝ)) (E:=(4081295753/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n4675 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n4686 : subboxTail N d hb 7 ![10,10,10]≤(9318571/7812500000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(4081295753/500000000000:ℝ)) (B:=(9318571/7812500000:ℝ)) (by decide) (by norm_num) (by norm_num) (n4679 N d hb hSeed) (by norm_num)

private theorem n4687 : subboxRatio N d hb 7 ![10,10,10]≤(501193488447/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(9318571/7812500000:ℝ)) (P:=(501193488447/500000000000:ℝ)) (n4686 N d hb hSeed) (by norm_num)

private theorem n5084 : subboxRatio N d hb 7 ![10,10,12]≤(1002987746579/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(501193488447/500000000000:ℝ)) (P:=(1002987746579/1000000000000:ℝ)) (Y:=(118072139/1000000000000:ℝ)) (E:=(1780341029/1000000000000:ℝ)) (C:=(4096090049/25000000000:ℝ)) (L:=(4836341/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n4687 N d hb hSeed) (n1826 N d hb hSeed) (n1365 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n5086 : subboxTail N d hb 7 ![10,10,12]≤(93367289/62500000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=7) (P:=(1002987746579/1000000000000:ℝ)) (E:=(93367289/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n5084 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n5087 : subboxTail N d hb 8 ![10,10,12]≤(58971939/100000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=8) (Y:=(93367289/62500000000:ℝ)) (B:=(58971939/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n5086 N d hb hSeed) (by norm_num)

private theorem n5088 : subboxRatio N d hb 8 ![10,10,12]≤(1001179786549/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(58971939/100000000000:ℝ)) (P:=(1001179786549/1000000000000:ℝ)) (n5087 N d hb hSeed) (by norm_num)

private theorem n5400 : subboxTail N d hb 12 ![10,10,16]≤(23521969/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(3283793/4000000000:ℝ)) (B:=(23521969/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n1840 N d hb hSeed) (by norm_num)

private theorem n5401 : subboxRatio N d hb 8 ![10,10,14]≤(500700022959/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,10,12]) (b:=![10,10,14]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1001179786549/1000000000000:ℝ)) (P:=(500700022959/500000000000:ℝ)) (Y:=(23521969/1000000000000:ℝ)) (E:=(3283793/4000000000:ℝ)) (C:=(6770783657/40000000000:ℝ)) (L:=(1990777/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n5088 N d hb hSeed) (n5400 N d hb hSeed) (n1840 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n5403 : subboxTail N d hb 8 ![10,10,14]≤(700023303/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=8) (P:=(500700022959/500000000000:ℝ)) (E:=(700023303/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n5401 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n5503 : subboxRatio N d hb 7 ![10,12,12]≤(501878254141/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![7,10,12]) (c₂:=![10,12,14])
    (A:=(1002987746579/1000000000000:ℝ)) (P:=(501878254141/500000000000:ℝ)) (Y:=(82722881/500000000000:ℝ)) (E:=(2254545223/1000000000000:ℝ)) (C:=(35055900393/200000000000:ℝ)) (L:=(115997/4000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n5084 N d hb hSeed) (n2315 N d hb hSeed) (n1956 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n5507 : subboxTail N d hb 7 ![10,12,12]≤(58695649/31250000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=7) (P:=(501878254141/500000000000:ℝ)) (E:=(58695649/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n5503 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n5508 : subboxTail N d hb 8 ![10,12,12]≤(383056157/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=7) (t:=8) (Y:=(58695649/31250000000:ℝ)) (B:=(383056157/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n5507 N d hb hSeed) (by norm_num)

private theorem n5509 : subboxRatio N d hb 8 ![10,12,12]≤(1001532811557/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,12,12] (t:=8) (Y:=(383056157/500000000000:ℝ)) (P:=(1001532811557/1000000000000:ℝ)) (n5508 N d hb hSeed) (by norm_num)

private theorem n5827 : subboxRatio N d hb 8 ![10,10,16]≤(500802047509/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1001179786549/1000000000000:ℝ)) (P:=(500802047509/500000000000:ℝ)) (Y:=(23521969/1000000000000:ℝ)) (E:=(3283793/4000000000:ℝ)) (C:=(14326097291/500000000000:ℝ)) (L:=(168489/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n5088 N d hb hSeed) (n5400 N d hb hSeed) (n1840 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n5830 : subboxTail N d hb 8 ![10,10,16]≤(32081921/40000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(500802047509/500000000000:ℝ)) (E:=(32081921/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n5827 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n5941 : subboxTail N d hb 12 ![10,12,16]≤(35174999/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,16] (s:=8) (t:=12) (Y:=(1073551107/1000000000000:ℝ)) (B:=(35174999/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2329 N d hb hSeed) (by norm_num)

private theorem n5942 : subboxRatio N d hb 8 ![10,12,14]≤(250455810203/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,12,12]) (b:=![10,12,14]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(1001532811557/1000000000000:ℝ)) (P:=(250455810203/250000000000:ℝ)) (Y:=(35174999/1000000000000:ℝ)) (E:=(1073551107/1000000000000:ℝ)) (C:=(45252824729/250000000000:ℝ)) (L:=(198971/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n5509 N d hb hSeed) (n5941 N d hb hSeed) (n2329 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n5944 : subboxTail N d hb 8 ![10,12,14]≤(227905291/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,14] (t:=8) (P:=(250455810203/250000000000:ℝ)) (E:=(227905291/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n5942 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n6046 : subboxRatio N d hb 7 ![12,12,12]≤(1004745890879/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=7) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(501878254141/500000000000:ℝ)) (P:=(1004745890879/1000000000000:ℝ)) (Y:=(4649057/20000000000:ℝ)) (E:=(2860450339/1000000000000:ℝ)) (C:=(187614748413/1000000000000:ℝ)) (L:=(21805791/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n5503 N d hb hSeed) (n2960 N d hb hSeed) (n2573 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n6052 : subboxTail N d hb 7 ![12,12,12]≤(1186479401/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=7) (P:=(1004745890879/1000000000000:ℝ)) (E:=(1186479401/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n6046 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n6053 : subboxTail N d hb 8 ![12,12,12]≤(250190989/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=7) (t:=8) (Y:=(1186479401/500000000000:ℝ)) (B:=(250190989/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n6052 N d hb hSeed) (by norm_num)

private theorem n6054 : subboxRatio N d hb 8 ![12,12,12]≤(1002002529441/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(250190989/250000000000:ℝ)) (P:=(1002002529441/1000000000000:ℝ)) (n6053 N d hb hSeed) (by norm_num)

private theorem n6271 : subboxTail N d hb 10 ![10,12,14]≤(158404677/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,14] (s:=8) (t:=10) (Y:=(227905291/250000000000:ℝ)) (B:=(158404677/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n5944 N d hb hSeed) (by norm_num)

private theorem n6272 : subboxRatio N d hb 7 ![10,12,16]≤(1005038514613/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=16)
    (a:=![10,10,12]) (b:=![10,12,16]) (c₁:=![7,10,12]) (c₂:=![10,12,14])
    (A:=(1002987746579/1000000000000:ℝ)) (P:=(1005038514613/1000000000000:ℝ)) (Y:=(158404677/1000000000000:ℝ)) (E:=(227905291/250000000000:ℝ)) (C:=(2623196401/500000000000:ℝ)) (L:=(831053/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n5084 N d hb hSeed) (n6271 N d hb hSeed) (n5944 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n6276 : subboxTail N d hb 7 ![10,12,16]≤(157454581/62500000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,16] (t:=7) (P:=(1005038514613/1000000000000:ℝ)) (E:=(157454581/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n6272 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n6282 : subboxTail N d hb 12 ![10,12,16]≤(35078689/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,16] (s:=7) (t:=12) (Y:=(157454581/62500000000:ℝ)) (B:=(35078689/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n6276 N d hb hSeed) (by norm_num)

private theorem n6283 : subboxRatio N d hb 8 ![10,12,16]≤(501044993723/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![10,12,12]) (b:=![10,12,16]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(1001532811557/1000000000000:ℝ)) (P:=(501044993723/500000000000:ℝ)) (Y:=(35078689/1000000000000:ℝ)) (E:=(157454581/62500000000:ℝ)) (C:=(32735159149/1000000000000:ℝ)) (L:=(574153/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n5509 N d hb hSeed) (n6282 N d hb hSeed) (n6276 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n6286 : subboxTail N d hb 8 ![10,12,16]≤(208998973/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,16] (t:=8) (P:=(501044993723/500000000000:ℝ)) (E:=(208998973/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n6283 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n6519 : subboxTail N d hb 12 ![12,12,16]≤(10591683/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(705115057/500000000000:ℝ)) (B:=(10591683/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n2974 N d hb hSeed) (by norm_num)

private theorem n6520 : subboxRatio N d hb 8 ![12,12,14]≤(200477663271/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1002002529441/1000000000000:ℝ)) (P:=(200477663271/200000000000:ℝ)) (Y:=(10591683/200000000000:ℝ)) (E:=(705115057/500000000000:ℝ)) (C:=(38757208809/200000000000:ℝ)) (L:=(10262601/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n6054 N d hb hSeed) (n6519 N d hb hSeed) (n2974 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n6522 : subboxTail N d hb 8 ![12,12,14]≤(1194159881/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(200477663271/200000000000:ℝ)) (E:=(1194159881/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n6520 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n6865 : subboxTail N d hb 10 ![12,12,14]≤(221987283/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=10) (Y:=(1194159881/1000000000000:ℝ)) (B:=(221987283/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n6522 N d hb hSeed) (by norm_num)

private theorem n6866 : subboxRatio N d hb 7 ![12,12,16]≤(503186544419/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=16)
    (a:=![10,12,12]) (b:=![12,12,16]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(501878254141/500000000000:ℝ)) (P:=(503186544419/500000000000:ℝ)) (Y:=(221987283/1000000000000:ℝ)) (E:=(1194159881/1000000000000:ℝ)) (C:=(6423871687/1000000000000:ℝ)) (L:=(1426017/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n5503 N d hb hSeed) (n6865 N d hb hSeed) (n6522 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n6870 : subboxTail N d hb 7 ![12,12,16]≤(3186576777/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=7) (P:=(503186544419/500000000000:ℝ)) (E:=(3186576777/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n6866 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n6877 : subboxTail N d hb 12 ![12,12,16]≤(52478893/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=7) (t:=12) (Y:=(3186576777/1000000000000:ℝ)) (B:=(52478893/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n6870 N d hb hSeed) (by norm_num)

private theorem n6878 : subboxRatio N d hb 8 ![12,12,16]≤(501369559601/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1002002529441/1000000000000:ℝ)) (P:=(501369559601/500000000000:ℝ)) (Y:=(52478893/1000000000000:ℝ)) (E:=(3186576777/1000000000000:ℝ)) (C:=(37439343337/1000000000000:ℝ)) (L:=(78591/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n6054 N d hb hSeed) (n6877 N d hb hSeed) (n6870 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n6881 : subboxTail N d hb 8 ![12,12,16]≤(136956217/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(501369559601/500000000000:ℝ)) (E:=(136956217/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n6878 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7000 : subboxTail N d hb 12 ![12,14,16]≤(8766827/125000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(1700676117/1000000000000:ℝ)) (B:=(8766827/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3382 N d hb hSeed) (by norm_num)

private theorem n7001 : subboxRatio N d hb 8 ![12,14,14]≤(1002854692299/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(200477663271/200000000000:ℝ)) (P:=(1002854692299/1000000000000:ℝ)) (Y:=(8766827/125000000000:ℝ)) (E:=(1700676117/1000000000000:ℝ)) (C:=(203074505943/1000000000000:ℝ)) (L:=(1780319/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n6520 N d hb hSeed) (n7000 N d hb hSeed) (n3382 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7241 : subboxRatio N d hb 7 ![12,14,16]≤(503753647787/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,16]) (b:=![12,14,16]) (c₁:=![7,12,16]) (c₂:=![12,14,16])
    (A:=(503186544419/500000000000:ℝ)) (P:=(503753647787/500000000000:ℝ)) (Y:=(8766827/125000000000:ℝ)) (E:=(1700676117/1000000000000:ℝ)) (C:=(203074505943/1000000000000:ℝ)) (L:=(1780319/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n6866 N d hb hSeed) (n7000 N d hb hSeed) (n3382 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7246 : subboxTail N d hb 7 ![12,14,16]≤(3753700677/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=7) (P:=(503753647787/500000000000:ℝ)) (E:=(3753700677/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7241 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7255 : subboxTail N d hb 12 ![12,14,16]≤(434321/6250000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=7) (t:=12) (Y:=(3753700677/1000000000000:ℝ)) (B:=(434321/6250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7246 N d hb hSeed) (by norm_num)

private theorem n7256 : subboxRatio N d hb 8 ![12,14,16]≤(200655154751/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(200477663271/200000000000:ℝ)) (P:=(200655154751/200000000000:ℝ)) (Y:=(434321/6250000000:ℝ)) (E:=(3753700677/1000000000000:ℝ)) (C:=(41112788877/1000000000000:ℝ)) (L:=(2856983/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n6520 N d hb hSeed) (n7255 N d hb hSeed) (n7246 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7259 : subboxTail N d hb 8 ![12,14,16]≤(204736409/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(200655154751/200000000000:ℝ)) (E:=(204736409/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7256 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7631 : subboxTail N d hb 12 ![14,14,16]≤(93250301/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(321307/156250000:ℝ)) (B:=(93250301/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n3801 N d hb hSeed) (by norm_num)

private theorem n7632 : subboxRatio N d hb 7 ![14,14,16]≤(126106711561/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,14,16]) (b:=![14,14,16]) (c₁:=![7,14,16]) (c₂:=![14,14,16])
    (A:=(503753647787/500000000000:ℝ)) (P:=(126106711561/125000000000:ℝ)) (Y:=(93250301/1000000000000:ℝ)) (E:=(321307/156250000:ℝ)) (C:=(851794893/4000000000:ℝ)) (L:=(4964383/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n7241 N d hb hSeed) (n7631 N d hb hSeed) (n3801 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7639 : subboxTail N d hb 7 ![14,14,16]≤(4426933001/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=7) (P:=(126106711561/125000000000:ℝ)) (E:=(4426933001/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7632 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7649 : subboxTail N d hb 12 ![14,14,16]≤(11525451/125000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=7) (t:=12) (Y:=(4426933001/1000000000000:ℝ)) (B:=(11525451/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7639 N d hb hSeed) (by norm_num)

private theorem n7650 : subboxRatio N d hb 8 ![14,14,16]≤(100392729257/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=7) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1002854692299/1000000000000:ℝ)) (P:=(100392729257/100000000000:ℝ)) (Y:=(11525451/125000000000:ℝ)) (E:=(4426933001/1000000000000:ℝ)) (C:=(45176852821/1000000000000:ℝ)) (L:=(1041367/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n7001 N d hb hSeed) (n7649 N d hb hSeed) (n7639 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7653 : subboxTail N d hb 8 ![14,14,16]≤(1963653857/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(100392729257/100000000000:ℝ)) (E:=(1963653857/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7650 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7788 : subboxRatio N d hb 8 ![14,16,16]≤(200902557577/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(100392729257/100000000000:ℝ)) (P:=(200902557577/200000000000:ℝ)) (Y:=(25025361/1000000000000:ℝ)) (E:=(1173472883/500000000000:ℝ)) (C:=(44020580103/200000000000:ℝ)) (L:=(2754077/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n7650 N d hb hSeed) (n4076 N d hb hSeed) (n3950 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7793 : subboxTail N d hb 8 ![14,16,16]≤(2256405431/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(200902557577/200000000000:ℝ)) (E:=(2256405431/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7788 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7924 : subboxTail N d hb 14 ![16,16,16]≤(396429/12500000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(2687130769/1000000000000:ℝ)) (B:=(396429/12500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n4102 N d hb hSeed) (by norm_num)

private theorem n7925 : subboxRatio N d hb 8 ![16,16,16]≤(502594153039/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(200902557577/200000000000:ℝ)) (P:=(502594153039/500000000000:ℝ)) (Y:=(396429/12500000000:ℝ)) (E:=(2687130769/1000000000000:ℝ)) (C:=(227678593937/1000000000000:ℝ)) (L:=(7220671/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n7788 N d hb hSeed) (n7924 N d hb hSeed) (n4102 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n7933 : subboxTail N d hb 8 ![16,16,16]≤(2594170497/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(502594153039/500000000000:ℝ)) (E:=(2594170497/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n7925 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n7946 : subboxTail N d hb 13 ![16,16,16]≤(980771/15625000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=13) (Y:=(2594170497/1000000000000:ℝ)) (B:=(980771/15625000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7933 N d hb hSeed) (by norm_num)

private theorem n8066 : subboxTail N d hb 8 ![8,8,10]≤(201902003/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(981166897/200000000000:ℝ)) (B:=(201902003/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n4238 N d hb hSeed) (by norm_num)

private theorem n8067 : subboxRatio N d hb 5 ![8,8,10]≤(1009810915163/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(201531403717/200000000000:ℝ)) (P:=(1009810915163/1000000000000:ℝ)) (Y:=(201902003/1000000000000:ℝ)) (E:=(981166897/200000000000:ℝ)) (C:=(119202443273/1000000000000:ℝ)) (L:=(6016803/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n8066 N d hb hSeed) (n4238 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n8069 : subboxTail N d hb 5 ![8,8,10]≤(490557563/100000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1009810915163/1000000000000:ℝ)) (E:=(490557563/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n8067 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n8221 : subboxTail N d hb 8 ![8,10,10]≤(151097671/500000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(6312186959/1000000000000:ℝ)) (B:=(151097671/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n4405 N d hb hSeed) (by norm_num)

private theorem n8222 : subboxRatio N d hb 5 ![8,10,10]≤(63288793573/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1009810915163/1000000000000:ℝ)) (P:=(63288793573/62500000000:ℝ)) (Y:=(151097671/500000000000:ℝ)) (E:=(6312186959/1000000000000:ℝ)) (C:=(16480939097/125000000000:ℝ)) (L:=(4980463/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n8067 N d hb hSeed) (n8221 N d hb hSeed) (n4405 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n8225 : subboxTail N d hb 5 ![8,10,10]≤(3155299943/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(63288793573/62500000000:ℝ)) (E:=(3155299943/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n8222 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n8470 : subboxTail N d hb 8 ![10,10,10]≤(28497379/62500000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(4081295753/500000000000:ℝ)) (B:=(28497379/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n4679 N d hb hSeed) (by norm_num)

private theorem n8471 : subboxRatio N d hb 5 ![10,10,10]≤(50815597629/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(63288793573/62500000000:ℝ)) (P:=(50815597629/50000000000:ℝ)) (Y:=(28497379/62500000000:ℝ)) (E:=(4081295753/500000000000:ℝ)) (C:=(9132953421/62500000000:ℝ)) (L:=(666279/10000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n8222 N d hb hSeed) (n8470 N d hb hSeed) (n4679 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n8475 : subboxTail N d hb 5 ![10,10,10]≤(4078259449/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(50815597629/50000000000:ℝ)) (E:=(4078259449/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n8471 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n8482 : subboxTail N d hb 7 ![10,10,10]≤(23830699/20000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(4078259449/500000000000:ℝ)) (B:=(23830699/20000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n8475 N d hb hSeed) (by norm_num)

private theorem n8483 : subboxRatio N d hb 7 ![10,10,10]≤(125298061207/125000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(23830699/20000000000:ℝ)) (P:=(125298061207/125000000000:ℝ)) (n8482 N d hb hSeed) (by norm_num)

private theorem n8842 : subboxTail N d hb 10 ![10,10,14]≤(56932549/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=10) (Y:=(700023303/1000000000000:ℝ)) (B:=(56932549/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n5403 N d hb hSeed) (by norm_num)

private theorem n8843 : subboxRatio N d hb 7 ![10,10,12]≤(31343141369/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(125298061207/125000000000:ℝ)) (P:=(31343141369/31250000000:ℝ)) (Y:=(56932549/500000000000:ℝ)) (E:=(700023303/1000000000000:ℝ)) (C:=(40664752699/250000000000:ℝ)) (L:=(578787/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n8483 N d hb hSeed) (n8842 N d hb hSeed) (n5403 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n8845 : subboxTail N d hb 7 ![10,10,12]≤(745132607/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=7) (P:=(31343141369/31250000000:ℝ)) (E:=(745132607/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n8843 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n8846 : subboxTail N d hb 8 ![10,10,12]≤(294045189/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=8) (Y:=(745132607/500000000000:ℝ)) (B:=(294045189/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n8845 N d hb hSeed) (by norm_num)

private theorem n8847 : subboxRatio N d hb 8 ![10,10,12]≤(1001176526607/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(294045189/500000000000:ℝ)) (P:=(1001176526607/1000000000000:ℝ)) (n8846 N d hb hSeed) (by norm_num)

private theorem n9122 : subboxTail N d hb 12 ![10,10,16]≤(22714363/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(32081921/40000000000:ℝ)) (B:=(22714363/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n5830 N d hb hSeed) (by norm_num)

private theorem n9123 : subboxRatio N d hb 8 ![10,10,14]≤(200279091513/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,10,12]) (b:=![10,10,14]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1001176526607/1000000000000:ℝ)) (P:=(200279091513/200000000000:ℝ)) (Y:=(22714363/1000000000000:ℝ)) (E:=(32081921/40000000000:ℝ)) (C:=(841434081/5000000000:ℝ)) (L:=(3822527/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n8847 N d hb hSeed) (n9122 N d hb hSeed) (n5830 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n9125 : subboxTail N d hb 8 ![10,10,14]≤(697729123/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=8) (P:=(200279091513/200000000000:ℝ)) (E:=(697729123/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n9123 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n9214 : subboxRatio N d hb 7 ![10,12,12]≤(1003740834847/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![7,10,12]) (c₂:=![10,12,14])
    (A:=(31343141369/31250000000:ℝ)) (P:=(1003740834847/1000000000000:ℝ)) (Y:=(158404677/1000000000000:ℝ)) (E:=(227905291/250000000000:ℝ)) (C:=(86880758837/500000000000:ℝ)) (L:=(27524637/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n8843 N d hb hSeed) (n6271 N d hb hSeed) (n5944 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n9217 : subboxTail N d hb 7 ![10,12,12]≤(58450749/31250000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=7) (P:=(1003740834847/1000000000000:ℝ)) (E:=(58450749/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n9214 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n9218 : subboxTail N d hb 8 ![10,12,12]≤(23826883/31250000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=7) (t:=8) (Y:=(58450749/31250000000:ℝ)) (B:=(23826883/31250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n9217 N d hb hSeed) (by norm_num)

private theorem n9219 : subboxRatio N d hb 8 ![10,12,12]≤(500762750929/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,12,12] (t:=8) (Y:=(23826883/31250000000:ℝ)) (P:=(500762750929/500000000000:ℝ)) (n9218 N d hb hSeed) (by norm_num)

private theorem n9513 : subboxRatio N d hb 8 ![10,10,16]≤(125199837351/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1001176526607/1000000000000:ℝ)) (P:=(125199837351/125000000000:ℝ)) (Y:=(22714363/1000000000000:ℝ)) (E:=(32081921/40000000000:ℝ)) (C:=(28320452507/1000000000000:ℝ)) (L:=(643281/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n8847 N d hb hSeed) (n9122 N d hb hSeed) (n5830 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n9516 : subboxTail N d hb 8 ![10,10,16]≤(159869983/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(125199837351/125000000000:ℝ)) (E:=(159869983/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n9513 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n9611 : subboxTail N d hb 12 ![10,12,16]≤(16890451/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,16] (s:=8) (t:=12) (Y:=(208998973/200000000000:ℝ)) (B:=(16890451/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n6286 N d hb hSeed) (by norm_num)

private theorem n9612 : subboxRatio N d hb 8 ![10,12,14]≤(500906687487/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,12,12]) (b:=![10,12,14]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(500762750929/500000000000:ℝ)) (P:=(500906687487/500000000000:ℝ)) (Y:=(16890451/500000000000:ℝ)) (E:=(208998973/200000000000:ℝ)) (C:=(35959077217/200000000000:ℝ)) (L:=(121473/20000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n9219 N d hb hSeed) (n9611 N d hb hSeed) (n6286 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n9614 : subboxTail N d hb 8 ![10,12,14]≤(906688233/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,14] (t:=8) (P:=(500906687487/500000000000:ℝ)) (E:=(906688233/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n9612 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n9708 : subboxRatio N d hb 7 ![12,12,12]≤(502358402781/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1003740834847/1000000000000:ℝ)) (P:=(502358402781/500000000000:ℝ)) (Y:=(221987283/1000000000000:ℝ)) (E:=(1194159881/1000000000000:ℝ)) (C:=(92947052791/500000000000:ℝ)) (L:=(41266127/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n9214 N d hb hSeed) (n6865 N d hb hSeed) (n6522 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n9712 : subboxTail N d hb 7 ![12,12,12]≤(2358415899/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=7) (P:=(502358402781/500000000000:ℝ)) (E:=(2358415899/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n9708 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n9713 : subboxTail N d hb 8 ![12,12,12]≤(993757571/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=7) (t:=8) (Y:=(2358415899/1000000000000:ℝ)) (B:=(993757571/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n9712 N d hb hSeed) (by norm_num)

private theorem n9714 : subboxRatio N d hb 8 ![12,12,12]≤(1001988502697/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(993757571/1000000000000:ℝ)) (P:=(1001988502697/1000000000000:ℝ)) (n9713 N d hb hSeed) (by norm_num)

private theorem n9929 : subboxRatio N d hb 8 ![10,12,16]≤(1002078558259/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,12,12]) (b:=![10,12,16]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(500762750929/500000000000:ℝ)) (P:=(1002078558259/1000000000000:ℝ)) (Y:=(16890451/500000000000:ℝ)) (E:=(208998973/200000000000:ℝ)) (C:=(16163190429/500000000000:ℝ)) (L:=(546007/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n9219 N d hb hSeed) (n9611 N d hb hSeed) (n6286 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n9932 : subboxTail N d hb 8 ![10,12,16]≤(1039280253/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,16] (t:=8) (P:=(1002078558259/1000000000000:ℝ)) (E:=(1039280253/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n9929 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n10137 : subboxTail N d hb 12 ![12,12,16]≤(12671051/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(136956217/100000000000:ℝ)) (B:=(12671051/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n6881 N d hb hSeed) (by norm_num)

private theorem n10138 : subboxRatio N d hb 8 ![12,12,14]≤(1002369799649/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1001988502697/1000000000000:ℝ)) (P:=(1002369799649/1000000000000:ℝ)) (Y:=(12671051/250000000000:ℝ)) (E:=(136956217/100000000000:ℝ)) (C:=(38474717089/200000000000:ℝ)) (L:=(4875151/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n9714 N d hb hSeed) (n10137 N d hb hSeed) (n6881 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n10140 : subboxTail N d hb 8 ![12,12,14]≤(1184901489/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1002369799649/1000000000000:ℝ)) (E:=(1184901489/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n10138 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n10141 : subboxTail N d hb 9 ![12,12,14]≤(255189341/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=9) (Y:=(1184901489/1000000000000:ℝ)) (B:=(255189341/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n10140 N d hb hSeed) (by norm_num)

private theorem n10478 : subboxRatio N d hb 8 ![12,12,16]≤(1002718093187/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1001988502697/1000000000000:ℝ)) (P:=(1002718093187/1000000000000:ℝ)) (Y:=(12671051/250000000000:ℝ)) (E:=(136956217/100000000000:ℝ)) (C:=(37007596377/1000000000000:ℝ)) (L:=(18757/10000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n9714 N d hb hSeed) (n10137 N d hb hSeed) (n6881 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n10481 : subboxTail N d hb 8 ![12,12,16]≤(84940569/62500000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1002718093187/1000000000000:ℝ)) (E:=(84940569/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n10478 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n10591 : subboxTail N d hb 12 ![12,14,16]≤(16571721/250000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(204736409/125000000000:ℝ)) (B:=(16571721/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7259 N d hb hSeed) (by norm_num)

private theorem n10592 : subboxRatio N d hb 8 ![12,14,14]≤(250707371991/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1002369799649/1000000000000:ℝ)) (P:=(250707371991/250000000000:ℝ)) (Y:=(16571721/250000000000:ℝ)) (E:=(204736409/125000000000:ℝ)) (C:=(100586864881/500000000000:ℝ)) (L:=(13335179/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n10138 N d hb hSeed) (n10591 N d hb hSeed) (n7259 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n10831 : subboxRatio N d hb 8 ![12,14,16]≤(250811737917/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1002369799649/1000000000000:ℝ)) (P:=(250811737917/250000000000:ℝ)) (Y:=(16571721/250000000000:ℝ)) (E:=(204736409/125000000000:ℝ)) (C:=(40470869547/1000000000000:ℝ)) (L:=(2682687/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n10138 N d hb hSeed) (n10591 N d hb hSeed) (n7259 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n10834 : subboxTail N d hb 8 ![12,14,16]≤(1623480113/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(250811737917/250000000000:ℝ)) (E:=(1623480113/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n10831 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n11200 : subboxTail N d hb 12 ![14,14,16]≤(87015657/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(1963653857/1000000000000:ℝ)) (B:=(87015657/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7653 N d hb hSeed) (by norm_num)

private theorem n11201 : subboxRatio N d hb 8 ![14,14,16]≤(1003887018167/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(250707371991/250000000000:ℝ)) (P:=(1003887018167/1000000000000:ℝ)) (Y:=(87015657/1000000000000:ℝ)) (E:=(1963653857/1000000000000:ℝ)) (C:=(22156567129/500000000000:ℝ)) (L:=(60249/15625000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n10592 N d hb hSeed) (n11200 N d hb hSeed) (n7653 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n11204 : subboxTail N d hb 8 ![14,14,16]≤(77740657/40000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1003887018167/1000000000000:ℝ)) (E:=(77740657/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n11201 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n11331 : subboxTail N d hb 14 ![14,16,16]≤(4672077/200000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(2256405431/1000000000000:ℝ)) (B:=(4672077/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7793 N d hb hSeed) (by norm_num)

private theorem n11332 : subboxRatio N d hb 8 ![14,16,16]≤(20089304813/20000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1003887018167/1000000000000:ℝ)) (P:=(20089304813/20000000000:ℝ)) (Y:=(4672077/200000000000:ℝ)) (E:=(2256405431/1000000000000:ℝ)) (C:=(54487175457/250000000000:ℝ)) (L:=(1018273/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n11201 N d hb hSeed) (n11331 N d hb hSeed) (n7793 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n11337 : subboxTail N d hb 8 ![14,16,16]≤(1116315727/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(20089304813/20000000000:ℝ)) (E:=(1116315727/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n11332 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n11463 : subboxTail N d hb 14 ![16,16,16]≤(14909649/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(2594170497/1000000000000:ℝ)) (B:=(14909649/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n7933 N d hb hSeed) (by norm_num)

private theorem n11464 : subboxRatio N d hb 8 ![16,16,16]≤(1005132246699/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=13) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(20089304813/20000000000:ℝ)) (P:=(1005132246699/1000000000000:ℝ)) (Y:=(14909649/500000000000:ℝ)) (E:=(980771/15625000000:ℝ)) (C:=(45136683593/200000000000:ℝ)) (L:=(6729721/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n11332 N d hb hSeed) (n11463 N d hb hSeed) (n7946 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n11472 : subboxTail N d hb 8 ![16,16,16]≤(320767531/125000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1005132246699/1000000000000:ℝ)) (E:=(320767531/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n11464 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n11485 : subboxTail N d hb 13 ![16,16,16]≤(61670949/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=13) (Y:=(320767531/125000000000:ℝ)) (B:=(61670949/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n11472 N d hb hSeed) (by norm_num)

private theorem n11605 : subboxTail N d hb 8 ![8,8,10]≤(100942479/500000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(490557563/100000000000:ℝ)) (B:=(100942479/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n8069 N d hb hSeed) (by norm_num)

private theorem n11606 : subboxRatio N d hb 5 ![8,8,10]≤(1009810896217/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(201531403717/200000000000:ℝ)) (P:=(1009810896217/1000000000000:ℝ)) (Y:=(100942479/500000000000:ℝ)) (E:=(490557563/100000000000:ℝ)) (C:=(23839985473/200000000000:ℝ)) (L:=(752021/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n11605 N d hb hSeed) (n8069 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n11608 : subboxTail N d hb 5 ![8,8,10]≤(4905566157/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1009810896217/1000000000000:ℝ)) (E:=(4905566157/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n11606 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n11751 : subboxTail N d hb 8 ![8,10,10]≤(151036891/500000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(3155299943/500000000000:ℝ)) (B:=(151036891/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n8225 N d hb hSeed) (by norm_num)

private theorem n11752 : subboxRatio N d hb 5 ![8,10,10]≤(253155134971/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1009810896217/1000000000000:ℝ)) (P:=(253155134971/250000000000:ℝ)) (Y:=(151036891/500000000000:ℝ)) (E:=(3155299943/500000000000:ℝ)) (C:=(65917125859/500000000000:ℝ)) (L:=(39823671/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n11606 N d hb hSeed) (n11751 N d hb hSeed) (n8225 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n11755 : subboxTail N d hb 5 ![8,10,10]≤(3155260617/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(253155134971/250000000000:ℝ)) (E:=(3155260617/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n11752 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n11985 : subboxTail N d hb 8 ![10,10,10]≤(91083089/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(4078259449/500000000000:ℝ)) (B:=(91083089/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n8475 N d hb hSeed) (by norm_num)

private theorem n11986 : subboxRatio N d hb 5 ![10,10,10]≤(203262233389/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(253155134971/250000000000:ℝ)) (P:=(203262233389/200000000000:ℝ)) (Y:=(91083089/200000000000:ℝ)) (E:=(4078259449/500000000000:ℝ)) (C:=(146083760167/1000000000000:ℝ)) (L:=(83161/1250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n11752 N d hb hSeed) (n11985 N d hb hSeed) (n8475 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n11990 : subboxTail N d hb 5 ![10,10,10]≤(4078063001/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(203262233389/200000000000:ℝ)) (E:=(4078063001/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n11986 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n11997 : subboxTail N d hb 7 ![10,10,10]≤(1191454597/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(4078063001/500000000000:ℝ)) (B:=(1191454597/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n11990 N d hb hSeed) (by norm_num)

private theorem n11998 : subboxRatio N d hb 7 ![10,10,10]≤(1002384328759/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(1191454597/1000000000000:ℝ)) (P:=(1002384328759/1000000000000:ℝ)) (n11997 N d hb hSeed) (by norm_num)

private theorem n12336 : subboxTail N d hb 10 ![10,10,14]≤(28349707/250000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=10) (Y:=(697729123/1000000000000:ℝ)) (B:=(28349707/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n9125 N d hb hSeed) (by norm_num)

private theorem n12337 : subboxRatio N d hb 7 ![10,10,12]≤(501489930367/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(1002384328759/1000000000000:ℝ)) (P:=(501489930367/500000000000:ℝ)) (Y:=(28349707/250000000000:ℝ)) (E:=(697729123/1000000000000:ℝ)) (C:=(162525576563/1000000000000:ℝ)) (L:=(18430209/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n11998 N d hb hSeed) (n12336 N d hb hSeed) (n9125 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n12339 : subboxTail N d hb 7 ![10,10,12]≤(59597347/40000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=7) (P:=(501489930367/500000000000:ℝ)) (E:=(59597347/40000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n12337 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n12340 : subboxTail N d hb 8 ![10,10,12]≤(293970429/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=8) (Y:=(59597347/40000000000:ℝ)) (B:=(293970429/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n12339 N d hb hSeed) (by norm_num)

private theorem n12341 : subboxRatio N d hb 8 ![10,10,12]≤(1001176227391/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(293970429/500000000000:ℝ)) (P:=(1001176227391/1000000000000:ℝ)) (n12340 N d hb hSeed) (by norm_num)

private theorem n12602 : subboxTail N d hb 12 ![10,10,16]≤(11299921/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(159869983/200000000000:ℝ)) (B:=(11299921/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n9516 N d hb hSeed) (by norm_num)

private theorem n12603 : subboxRatio N d hb 8 ![10,10,14]≤(500697498559/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,10,12]) (b:=![10,10,14]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1001176227391/1000000000000:ℝ)) (P:=(500697498559/500000000000:ℝ)) (Y:=(11299921/500000000000:ℝ)) (E:=(159869983/200000000000:ℝ)) (C:=(168145107379/1000000000000:ℝ)) (L:=(950013/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n12341 N d hb hSeed) (n12602 N d hb hSeed) (n9516 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n12605 : subboxTail N d hb 8 ![10,10,14]≤(697498899/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=8) (P:=(500697498559/500000000000:ℝ)) (E:=(697498899/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n12603 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n12687 : subboxTail N d hb 10 ![10,12,14]≤(157333961/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,14] (s:=8) (t:=10) (Y:=(906688233/1000000000000:ℝ)) (B:=(157333961/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n9614 N d hb hSeed) (by norm_num)

private theorem n12688 : subboxRatio N d hb 7 ![10,12,12]≤(1003738973031/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![7,10,12]) (c₂:=![10,12,14])
    (A:=(501489930367/500000000000:ℝ)) (P:=(1003738973031/1000000000000:ℝ)) (Y:=(157333961/1000000000000:ℝ)) (E:=(906688233/1000000000000:ℝ)) (C:=(173525976487/1000000000000:ℝ)) (L:=(27301529/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n12337 N d hb hSeed) (n12687 N d hb hSeed) (n9614 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n12691 : subboxTail N d hb 7 ![10,12,12]≤(37389861/20000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=7) (P:=(1003738973031/1000000000000:ℝ)) (E:=(37389861/20000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n12688 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n12692 : subboxTail N d hb 8 ![10,12,12]≤(38101329/50000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=7) (t:=8) (Y:=(37389861/20000000000:ℝ)) (B:=(38101329/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n12691 N d hb hSeed) (by norm_num)

private theorem n12693 : subboxRatio N d hb 8 ![10,12,12]≤(200304926769/200000000000:ℝ) :=
  ratio_from_tail N d hb ![10,12,12] (t:=8) (Y:=(38101329/50000000000:ℝ)) (P:=(200304926769/200000000000:ℝ)) (n12692 N d hb hSeed) (by norm_num)

private theorem n12978 : subboxRatio N d hb 8 ![10,10,16]≤(1001598151077/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1001176227391/1000000000000:ℝ)) (P:=(1001598151077/1000000000000:ℝ)) (Y:=(11299921/500000000000:ℝ)) (E:=(159869983/200000000000:ℝ)) (C:=(1767048571/62500000000:ℝ)) (L:=(7987/12500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n12341 N d hb hSeed) (n12602 N d hb hSeed) (n9516 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n12981 : subboxTail N d hb 8 ![10,10,16]≤(799076049/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(1001598151077/1000000000000:ℝ)) (E:=(799076049/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n12978 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n13068 : subboxTail N d hb 12 ![10,12,16]≤(16752091/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,16] (s:=8) (t:=12) (Y:=(1039280253/1000000000000:ℝ)) (B:=(16752091/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n9932 N d hb hSeed) (by norm_num)

private theorem n13069 : subboxRatio N d hb 8 ![10,12,14]≤(500906048349/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,12,12]) (b:=![10,12,14]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(200304926769/200000000000:ℝ)) (P:=(500906048349/500000000000:ℝ)) (Y:=(16752091/500000000000:ℝ)) (E:=(1039280253/1000000000000:ℝ)) (C:=(179549074903/1000000000000:ℝ)) (L:=(1503911/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n12693 N d hb hSeed) (n13068 N d hb hSeed) (n9932 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n13071 : subboxTail N d hb 8 ![10,12,14]≤(906049093/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,14] (t:=8) (P:=(500906048349/500000000000:ℝ)) (E:=(906049093/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n13069 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n13159 : subboxTail N d hb 10 ![12,12,14]≤(109919011/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=10) (Y:=(1184901489/1000000000000:ℝ)) (B:=(109919011/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n10140 N d hb hSeed) (by norm_num)

private theorem n13160 : subboxRatio N d hb 7 ![12,12,12]≤(62794528733/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=9) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1003738973031/1000000000000:ℝ)) (P:=(62794528733/62500000000:ℝ)) (Y:=(109919011/500000000000:ℝ)) (E:=(255189341/500000000000:ℝ)) (C:=(18553274219/100000000000:ℝ)) (L:=(40787151/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n12688 N d hb hSeed) (n13159 N d hb hSeed) (n10141 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n13164 : subboxTail N d hb 7 ![12,12,12]≤(1178121473/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=7) (P:=(62794528733/62500000000:ℝ)) (E:=(1178121473/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n13160 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n13165 : subboxTail N d hb 8 ![12,12,12]≤(992711229/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=7) (t:=8) (Y:=(1178121473/500000000000:ℝ)) (B:=(992711229/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n13164 N d hb hSeed) (by norm_num)

private theorem n13166 : subboxRatio N d hb 8 ![12,12,12]≤(500993203967/500000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(992711229/1000000000000:ℝ)) (P:=(500993203967/500000000000:ℝ)) (n13165 N d hb hSeed) (by norm_num)

private theorem n13368 : subboxRatio N d hb 8 ![10,12,16]≤(1002077042491/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,12,12]) (b:=![10,12,16]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(200304926769/200000000000:ℝ)) (P:=(1002077042491/1000000000000:ℝ)) (Y:=(16752091/500000000000:ℝ)) (E:=(1039280253/1000000000000:ℝ)) (C:=(32237870299/1000000000000:ℝ)) (L:=(1080103/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n12693 N d hb hSeed) (n13068 N d hb hSeed) (n9932 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n13371 : subboxTail N d hb 8 ![10,12,16]≤(519261183/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,16] (t:=8) (P:=(1002077042491/1000000000000:ℝ)) (E:=(519261183/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n13368 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n13562 : subboxTail N d hb 12 ![12,12,16]≤(50101731/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(84940569/62500000000:ℝ)) (B:=(50101731/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n10481 N d hb hSeed) (by norm_num)

private theorem n13563 : subboxRatio N d hb 8 ![12,12,14]≤(501183402307/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(500993203967/500000000000:ℝ)) (P:=(501183402307/500000000000:ℝ)) (Y:=(50101731/1000000000000:ℝ)) (E:=(84940569/62500000000:ℝ)) (C:=(192003343359/1000000000000:ℝ)) (L:=(9619699/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n13166 N d hb hSeed) (n13562 N d hb hSeed) (n10481 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n13565 : subboxTail N d hb 8 ![12,12,14]≤(236680793/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(501183402307/500000000000:ℝ)) (E:=(236680793/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n13563 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n13875 : subboxRatio N d hb 8 ![12,12,16]≤(1002714548201/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(500993203967/500000000000:ℝ)) (P:=(1002714548201/1000000000000:ℝ)) (Y:=(50101731/1000000000000:ℝ)) (E:=(84940569/62500000000:ℝ)) (C:=(18432641931/500000000000:ℝ)) (L:=(923507/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n13166 N d hb hSeed) (n13562 N d hb hSeed) (n10481 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n13878 : subboxTail N d hb 8 ![12,12,16]≤(1357276601/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(1002714548201/1000000000000:ℝ)) (E:=(1357276601/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n13875 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n13976 : subboxTail N d hb 12 ![12,14,16]≤(65413963/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(1623480113/1000000000000:ℝ)) (B:=(65413963/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n10834 N d hb hSeed) (by norm_num)

private theorem n13977 : subboxRatio N d hb 8 ![12,14,14]≤(1002825176163/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(501183402307/500000000000:ℝ)) (P:=(1002825176163/1000000000000:ℝ)) (Y:=(65413963/1000000000000:ℝ)) (E:=(1623480113/1000000000000:ℝ)) (C:=(40145950023/200000000000:ℝ)) (L:=(410329/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n13563 N d hb hSeed) (n13976 N d hb hSeed) (n10834 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n14201 : subboxRatio N d hb 8 ![12,14,16]≤(250810458589/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(501183402307/500000000000:ℝ)) (P:=(250810458589/250000000000:ℝ)) (Y:=(65413963/1000000000000:ℝ)) (E:=(1623480113/1000000000000:ℝ)) (C:=(20146216291/500000000000:ℝ)) (L:=(2635687/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n13563 N d hb hSeed) (n13976 N d hb hSeed) (n10834 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n14204 : subboxTail N d hb 8 ![12,14,16]≤(1620921437/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(250810458589/250000000000:ℝ)) (E:=(1620921437/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n14201 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n14551 : subboxTail N d hb 12 ![14,14,16]≤(42840283/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(77740657/40000000000:ℝ)) (B:=(42840283/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n11204 N d hb hSeed) (by norm_num)

private theorem n14552 : subboxRatio N d hb 8 ![14,14,16]≤(1003879555151/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1002825176163/1000000000000:ℝ)) (P:=(1003879555151/1000000000000:ℝ)) (Y:=(42840283/500000000000:ℝ)) (E:=(77740657/40000000000:ℝ)) (C:=(22042665783/500000000000:ℝ)) (L:=(472157/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n13977 N d hb hSeed) (n14551 N d hb hSeed) (n11204 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n14555 : subboxTail N d hb 8 ![14,14,16]≤(15518279/8000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1003879555151/1000000000000:ℝ)) (E:=(15518279/8000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n14552 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n14674 : subboxTail N d hb 14 ![14,16,16]≤(22931361/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(1116315727/500000000000:ℝ)) (B:=(22931361/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n11337 N d hb hSeed) (by norm_num)

private theorem n14675 : subboxRatio N d hb 8 ![14,16,16]≤(1004456321291/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1003879555151/1000000000000:ℝ)) (P:=(1004456321291/1000000000000:ℝ)) (Y:=(22931361/1000000000000:ℝ)) (E:=(1116315727/500000000000:ℝ)) (C:=(108686165891/500000000000:ℝ)) (L:=(4984643/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n14552 N d hb hSeed) (n14674 N d hb hSeed) (n11337 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n14680 : subboxTail N d hb 8 ![14,16,16]≤(557042927/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1004456321291/1000000000000:ℝ)) (E:=(557042927/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n14675 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n14801 : subboxTail N d hb 14 ![16,16,16]≤(14628867/500000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(320767531/125000000000:ℝ)) (B:=(14628867/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n11472 N d hb hSeed) (by norm_num)

private theorem n14802 : subboxRatio N d hb 8 ![16,16,16]≤(1005121546713/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=13) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1004456321291/1000000000000:ℝ)) (P:=(1005121546713/1000000000000:ℝ)) (Y:=(14628867/500000000000:ℝ)) (E:=(61670949/1000000000000:ℝ)) (C:=(225071295853/1000000000000:ℝ)) (L:=(1646269/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n14675 N d hb hSeed) (n14801 N d hb hSeed) (n11485 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n14810 : subboxTail N d hb 8 ![16,16,16]≤(51215803/20000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1005121546713/1000000000000:ℝ)) (E:=(51215803/20000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n14802 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n14941 : subboxTail N d hb 8 ![8,8,10]≤(100942167/500000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(4905566157/1000000000000:ℝ)) (B:=(100942167/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n11608 N d hb hSeed) (by norm_num)

private theorem n14942 : subboxRatio N d hb 5 ![8,8,10]≤(252452723881/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(201531403717/200000000000:ℝ)) (P:=(252452723881/250000000000:ℝ)) (Y:=(100942167/500000000000:ℝ)) (E:=(4905566157/1000000000000:ℝ)) (C:=(74499897/625000000:ℝ)) (L:=(24064579/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n14941 N d hb hSeed) (n11608 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n14944 : subboxTail N d hb 5 ![8,8,10]≤(490556581/100000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(252452723881/250000000000:ℝ)) (E:=(490556581/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n14942 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n15074 : subboxTail N d hb 8 ![8,10,10]≤(151033879/500000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(3155260617/500000000000:ℝ)) (B:=(151033879/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n11755 N d hb hSeed) (by norm_num)

private theorem n15075 : subboxRatio N d hb 5 ![8,10,10]≤(506310266199/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(252452723881/250000000000:ℝ)) (P:=(506310266199/500000000000:ℝ)) (Y:=(151033879/500000000000:ℝ)) (E:=(3155260617/500000000000:ℝ)) (C:=(32958398603/250000000000:ℝ)) (L:=(19911339/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n14942 N d hb hSeed) (n15074 N d hb hSeed) (n11755 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n15078 : subboxTail N d hb 5 ![8,10,10]≤(6310517491/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(506310266199/500000000000:ℝ)) (E:=(6310517491/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n15075 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n15294 : subboxTail N d hb 8 ![10,10,10]≤(227690173/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(4078063001/500000000000:ℝ)) (B:=(227690173/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n11990 N d hb hSeed) (by norm_num)

private theorem n15295 : subboxRatio N d hb 5 ![10,10,10]≤(1016311119497/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(506310266199/500000000000:ℝ)) (P:=(1016311119497/1000000000000:ℝ)) (Y:=(227690173/500000000000:ℝ)) (E:=(4078063001/500000000000:ℝ)) (C:=(146080945401/1000000000000:ℝ)) (L:=(66522391/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n15075 N d hb hSeed) (n15294 N d hb hSeed) (n11990 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n15299 : subboxTail N d hb 5 ![10,10,10]≤(8156102273/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(1016311119497/1000000000000:ℝ)) (E:=(8156102273/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n15295 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n15306 : subboxTail N d hb 7 ![10,10,10]≤(74465609/62500000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(8156102273/1000000000000:ℝ)) (B:=(74465609/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n15299 N d hb hSeed) (by norm_num)

private theorem n15307 : subboxRatio N d hb 7 ![10,10,10]≤(1002384319041/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(74465609/62500000000:ℝ)) (P:=(1002384319041/1000000000000:ℝ)) (n15306 N d hb hSeed) (by norm_num)

private theorem n15626 : subboxTail N d hb 10 ![10,10,14]≤(56676029/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=10) (Y:=(697498899/1000000000000:ℝ)) (B:=(56676029/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n12605 N d hb hSeed) (by norm_num)

private theorem n15627 : subboxRatio N d hb 7 ![10,10,12]≤(125372475241/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(1002384319041/1000000000000:ℝ)) (P:=(125372475241/125000000000:ℝ)) (Y:=(56676029/500000000000:ℝ)) (E:=(697498899/1000000000000:ℝ)) (C:=(40628041909/250000000000:ℝ)) (L:=(575659/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n15307 N d hb hSeed) (n15626 N d hb hSeed) (n12605 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n15629 : subboxTail N d hb 7 ![10,10,12]≤(93119017/62500000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=7) (P:=(125372475241/125000000000:ℝ)) (E:=(93119017/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n15627 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n15630 : subboxTail N d hb 8 ![10,10,12]≤(587927597/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=8) (Y:=(93119017/62500000000:ℝ)) (B:=(587927597/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n15629 N d hb hSeed) (by norm_num)

private theorem n15631 : subboxRatio N d hb 8 ![10,10,12]≤(1001176200853/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(587927597/1000000000000:ℝ)) (P:=(1001176200853/1000000000000:ℝ)) (n15630 N d hb hSeed) (by norm_num)

private theorem n15878 : subboxTail N d hb 12 ![10,10,16]≤(22588229/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(799076049/1000000000000:ℝ)) (B:=(22588229/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n12981 N d hb hSeed) (by norm_num)

private theorem n15879 : subboxRatio N d hb 8 ![10,10,14]≤(200278990973/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,10,12]) (b:=![10,10,14]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1001176200853/1000000000000:ℝ)) (P:=(200278990973/200000000000:ℝ)) (Y:=(22588229/1000000000000:ℝ)) (E:=(799076049/1000000000000:ℝ)) (C:=(5254084533/31250000000:ℝ)) (L:=(1898887/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n15631 N d hb hSeed) (n15878 N d hb hSeed) (n12981 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n15881 : subboxTail N d hb 8 ![10,10,14]≤(174369443/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=8) (P:=(200278990973/200000000000:ℝ)) (E:=(174369443/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n15879 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n15959 : subboxTail N d hb 10 ![10,12,14]≤(157195339/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,14] (s:=8) (t:=10) (Y:=(906049093/1000000000000:ℝ)) (B:=(157195339/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n13071 N d hb hSeed) (by norm_num)

private theorem n15960 : subboxRatio N d hb 7 ![10,12,12]≤(501869382219/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![7,10,12]) (c₂:=![10,12,14])
    (A:=(125372475241/125000000000:ℝ)) (P:=(501869382219/500000000000:ℝ)) (Y:=(157195339/1000000000000:ℝ)) (E:=(906049093/1000000000000:ℝ)) (C:=(17349538807/100000000000:ℝ)) (L:=(13636333/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n15627 N d hb hSeed) (n15959 N d hb hSeed) (n13071 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n15963 : subboxTail N d hb 7 ![10,12,12]≤(116836797/62500000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=7) (P:=(501869382219/500000000000:ℝ)) (E:=(116836797/62500000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n15960 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n15964 : subboxTail N d hb 8 ![10,12,12]≤(380988997/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=7) (t:=8) (Y:=(116836797/62500000000:ℝ)) (B:=(380988997/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n15963 N d hb hSeed) (by norm_num)

private theorem n15965 : subboxRatio N d hb 8 ![10,12,12]≤(1001524536599/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,12,12] (t:=8) (Y:=(380988997/500000000000:ℝ)) (P:=(1001524536599/1000000000000:ℝ)) (n15964 N d hb hSeed) (by norm_num)

private theorem n16235 : subboxRatio N d hb 8 ![10,10,16]≤(1001598100609/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(1001176200853/1000000000000:ℝ)) (P:=(1001598100609/1000000000000:ℝ)) (Y:=(22588229/1000000000000:ℝ)) (E:=(799076049/1000000000000:ℝ)) (C:=(28267933983/1000000000000:ℝ)) (L:=(319261/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n15631 N d hb hSeed) (n15878 N d hb hSeed) (n12981 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n16238 : subboxTail N d hb 8 ![10,10,16]≤(159810163/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(1001598100609/1000000000000:ℝ)) (E:=(159810163/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n16235 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n16242 : subboxTail N d hb 10 ![10,10,16]≤(26868783/200000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=10) (Y:=(159810163/200000000000:ℝ)) (B:=(26868783/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n16238 N d hb hSeed) (by norm_num)

private theorem n16321 : subboxTail N d hb 12 ![10,12,16]≤(1673377/50000000000:ℝ) :=
  tail_R1 N d hb ![10,12,16] (s:=8) (t:=12) (Y:=(519261183/500000000000:ℝ)) (B:=(1673377/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n13371 N d hb hSeed) (by norm_num)

private theorem n16322 : subboxRatio N d hb 8 ![10,12,14]≤(500905974037/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,12,12]) (b:=![10,12,14]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(1001524536599/1000000000000:ℝ)) (P:=(500905974037/500000000000:ℝ)) (Y:=(1673377/50000000000:ℝ)) (E:=(519261183/500000000000:ℝ)) (C:=(35903266619/200000000000:ℝ)) (L:=(600797/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n15965 N d hb hSeed) (n16321 N d hb hSeed) (n13371 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n16324 : subboxTail N d hb 8 ![10,12,14]≤(905974781/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,14] (t:=8) (P:=(500905974037/500000000000:ℝ)) (E:=(905974781/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n16322 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n16407 : subboxTail N d hb 10 ![12,12,14]≤(219490777/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=10) (Y:=(236680793/200000000000:ℝ)) (B:=(219490777/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n13565 N d hb hSeed) (by norm_num)

private theorem n16408 : subboxRatio N d hb 7 ![12,12,12]≤(251177967067/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(501869382219/500000000000:ℝ)) (P:=(251177967067/250000000000:ℝ)) (Y:=(219490777/1000000000000:ℝ)) (E:=(236680793/200000000000:ℝ)) (C:=(185474092949/1000000000000:ℝ)) (L:=(10177463/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n15960 N d hb hSeed) (n16407 N d hb hSeed) (n13565 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n16412 : subboxTail N d hb 7 ![12,12,12]≤(2355947211/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=7) (P:=(251177967067/250000000000:ℝ)) (E:=(2355947211/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n16408 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n16413 : subboxTail N d hb 8 ![12,12,12]≤(496284417/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=7) (t:=8) (Y:=(2355947211/1000000000000:ℝ)) (B:=(496284417/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n16412 N d hb hSeed) (by norm_num)

private theorem n16414 : subboxRatio N d hb 8 ![12,12,12]≤(1001986122861/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(496284417/500000000000:ℝ)) (P:=(1001986122861/1000000000000:ℝ)) (n16413 N d hb hSeed) (by norm_num)

private theorem n16609 : subboxRatio N d hb 8 ![10,12,16]≤(50103843269/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,12,12]) (b:=![10,12,16]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(1001524536599/1000000000000:ℝ)) (P:=(50103843269/50000000000:ℝ)) (Y:=(1673377/50000000000:ℝ)) (E:=(519261183/500000000000:ℝ)) (C:=(4028264231/125000000000:ℝ)) (L:=(4213/3906250000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n15965 N d hb hSeed) (n16321 N d hb hSeed) (n13371 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n16612 : subboxTail N d hb 8 ![10,12,16]≤(103843381/100000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,16] (t:=8) (P:=(50103843269/50000000000:ℝ)) (E:=(103843381/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n16609 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n16795 : subboxTail N d hb 12 ![12,12,16]≤(50003747/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(1357276601/1000000000000:ℝ)) (B:=(50003747/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n13878 N d hb hSeed) (by norm_num)

private theorem n16796 : subboxRatio N d hb 8 ![12,12,14]≤(25059159483/25000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1001986122861/1000000000000:ℝ)) (P:=(25059159483/25000000000:ℝ)) (Y:=(50003747/1000000000000:ℝ)) (E:=(1357276601/1000000000000:ℝ)) (C:=(191940708493/1000000000000:ℝ)) (L:=(4798877/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n16414 N d hb hSeed) (n16795 N d hb hSeed) (n13878 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n16798 : subboxTail N d hb 8 ![12,12,14]≤(1183191317/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(25059159483/25000000000:ℝ)) (E:=(1183191317/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n16796 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n17093 : subboxRatio N d hb 8 ![12,12,16]≤(501357020831/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1001986122861/1000000000000:ℝ)) (P:=(501357020831/500000000000:ℝ)) (Y:=(50003747/1000000000000:ℝ)) (E:=(1357276601/1000000000000:ℝ)) (C:=(36841235577/1000000000000:ℝ)) (L:=(1842199/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n16414 N d hb hSeed) (n16795 N d hb hSeed) (n13878 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n17096 : subboxTail N d hb 8 ![12,12,16]≤(135702333/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(501357020831/500000000000:ℝ)) (E:=(135702333/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n17093 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n17190 : subboxTail N d hb 12 ![12,14,16]≤(65259381/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(1620921437/1000000000000:ℝ)) (B:=(65259381/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n14204 N d hb hSeed) (by norm_num)

private theorem n17191 : subboxRatio N d hb 8 ![12,14,14]≤(1002824535213/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(25059159483/25000000000:ℝ)) (P:=(1002824535213/1000000000000:ℝ)) (Y:=(65259381/1000000000000:ℝ)) (E:=(1620921437/1000000000000:ℝ)) (C:=(200650613561/1000000000000:ℝ)) (L:=(6547167/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n16796 N d hb hSeed) (n17190 N d hb hSeed) (n14204 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n17401 : subboxRatio N d hb 8 ![12,14,16]≤(501620534183/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(25059159483/25000000000:ℝ)) (P:=(501620534183/500000000000:ℝ)) (Y:=(65259381/1000000000000:ℝ)) (E:=(1620921437/1000000000000:ℝ)) (C:=(40260668723/1000000000000:ℝ)) (L:=(1313693/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n16796 N d hb hSeed) (n17190 N d hb hSeed) (n14204 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n17404 : subboxTail N d hb 8 ![12,14,16]≤(1620538439/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(501620534183/500000000000:ℝ)) (E:=(1620538439/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n17401 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n17411 : subboxTail N d hb 11 ![12,14,16]≤(36410077/250000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=11) (Y:=(1620538439/1000000000000:ℝ)) (B:=(36410077/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n17404 N d hb hSeed) (by norm_num)

private theorem n17730 : subboxTail N d hb 12 ![14,14,16]≤(21358481/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(15518279/8000000000:ℝ)) (B:=(21358481/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n14555 N d hb hSeed) (by norm_num)

private theorem n17731 : subboxRatio N d hb 8 ![14,14,16]≤(31371199503/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1002824535213/1000000000000:ℝ)) (P:=(31371199503/31250000000:ℝ)) (Y:=(21358481/250000000000:ℝ)) (E:=(15518279/8000000000:ℝ)) (C:=(22021494523/500000000000:ℝ)) (L:=(752553/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n17191 N d hb hSeed) (n17730 N d hb hSeed) (n14555 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n17734 : subboxTail N d hb 8 ![14,14,16]≤(1939199341/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(31371199503/31250000000:ℝ)) (E:=(1939199341/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n17731 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n17843 : subboxTail N d hb 14 ![14,16,16]≤(1142563/50000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(557042927/250000000000:ℝ)) (B:=(1142563/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n14680 N d hb hSeed) (by norm_num)

private theorem n17844 : subboxRatio N d hb 8 ![14,16,16]≤(1004454910207/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(31371199503/31250000000:ℝ)) (P:=(1004454910207/1000000000000:ℝ)) (Y:=(1142563/50000000000:ℝ)) (E:=(557042927/250000000000:ℝ)) (C:=(4345273941/20000000000:ℝ)) (L:=(4964749/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n17731 N d hb hSeed) (n17843 N d hb hSeed) (n14680 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n17849 : subboxTail N d hb 8 ![14,16,16]≤(556866539/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1004454910207/1000000000000:ℝ)) (E:=(556866539/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n17844 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n17963 : subboxTail N d hb 14 ![16,16,16]≤(29151069/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(51215803/20000000000:ℝ)) (B:=(29151069/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n14810 N d hb hSeed) (by norm_num)

private theorem n17964 : subboxRatio N d hb 8 ![16,16,16]≤(40204793521/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1004454910207/1000000000000:ℝ)) (P:=(40204793521/40000000000:ℝ)) (Y:=(29151069/1000000000000:ℝ)) (E:=(51215803/20000000000:ℝ)) (C:=(8998155407/40000000000:ℝ)) (L:=(3278823/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n17844 N d hb hSeed) (n17963 N d hb hSeed) (n14810 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n17972 : subboxTail N d hb 8 ![16,16,16]≤(2559935789/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(40204793521/40000000000:ℝ)) (E:=(2559935789/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n17964 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n18103 : subboxTail N d hb 8 ![8,8,10]≤(25235539/125000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(490556581/100000000000:ℝ)) (B:=(25235539/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n14944 N d hb hSeed) (by norm_num)

private theorem n18104 : subboxRatio N d hb 5 ![8,8,10]≤(1009810895499/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(201531403717/200000000000:ℝ)) (P:=(1009810895499/1000000000000:ℝ)) (Y:=(25235539/125000000000:ℝ)) (E:=(490556581/100000000000:ℝ)) (C:=(119199832161/1000000000000:ℝ)) (L:=(376009/15625000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n18103 N d hb hSeed) (n14944 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n18106 : subboxTail N d hb 5 ![8,8,10]≤(2452782899/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,8,10] (t:=5) (P:=(1009810895499/1000000000000:ℝ)) (E:=(2452782899/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n18104 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n18110 : subboxTail N d hb 7 ![8,8,10]≤(292371309/500000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=7) (Y:=(2452782899/500000000000:ℝ)) (B:=(292371309/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n18106 N d hb hSeed) (by norm_num)

private theorem n18226 : subboxTail N d hb 8 ![8,10,10]≤(18879217/62500000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(6310517491/1000000000000:ℝ)) (B:=(18879217/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n15078 N d hb hSeed) (by norm_num)

private theorem n18227 : subboxRatio N d hb 5 ![8,10,10]≤(253155133013/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(1009810895499/1000000000000:ℝ)) (P:=(253155133013/250000000000:ℝ)) (Y:=(18879217/62500000000:ℝ)) (E:=(6310517491/1000000000000:ℝ)) (C:=(131833563329/1000000000000:ℝ)) (L:=(39822631/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n18104 N d hb hSeed) (n18226 N d hb hSeed) (n15078 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n18230 : subboxTail N d hb 5 ![8,10,10]≤(3155258659/500000000000:ℝ) :=
  tail_R3_phi N d hb ![8,10,10] (t:=5) (P:=(253155133013/250000000000:ℝ)) (E:=(3155258659/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n18227 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n18433 : subboxTail N d hb 8 ![10,10,10]≤(227689113/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(8156102273/1000000000000:ℝ)) (B:=(227689113/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n15299 N d hb hSeed) (by norm_num)

private theorem n18434 : subboxRatio N d hb 5 ![10,10,10]≤(254077779191/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(253155133013/250000000000:ℝ)) (P:=(254077779191/250000000000:ℝ)) (Y:=(227689113/500000000000:ℝ)) (E:=(8156102273/1000000000000:ℝ)) (C:=(18260096919/125000000000:ℝ)) (L:=(16630501/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n18227 N d hb hSeed) (n18433 N d hb hSeed) (n15299 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n18438 : subboxTail N d hb 5 ![10,10,10]≤(4078050453/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(254077779191/250000000000:ℝ)) (E:=(4078050453/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n18434 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n18445 : subboxTail N d hb 7 ![10,10,10]≤(148931183/125000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(4078050453/500000000000:ℝ)) (B:=(148931183/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n18438 N d hb hSeed) (by norm_num)

private theorem n18446 : subboxRatio N d hb 7 ![10,10,10]≤(12529803981/12500000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(148931183/125000000000:ℝ)) (P:=(12529803981/12500000000:ℝ)) (n18445 N d hb hSeed) (by norm_num)

private theorem n18745 : subboxTail N d hb 10 ![10,10,14]≤(56673883/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=10) (Y:=(174369443/250000000000:ℝ)) (B:=(56673883/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n15881 N d hb hSeed) (by norm_num)

private theorem n18746 : subboxRatio N d hb 7 ![10,10,12]≤(1002979796929/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(12529803981/12500000000:ℝ)) (P:=(1002979796929/1000000000000:ℝ)) (Y:=(56673883/500000000000:ℝ)) (E:=(174369443/250000000000:ℝ)) (C:=(162510936621/1000000000000:ℝ)) (L:=(18420251/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n18446 N d hb hSeed) (n18745 N d hb hSeed) (n15881 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n18748 : subboxTail N d hb 7 ![10,10,12]≤(372475443/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=7) (P:=(1002979796929/1000000000000:ℝ)) (E:=(372475443/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n18746 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n18749 : subboxTail N d hb 8 ![10,10,12]≤(58792647/100000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=8) (Y:=(372475443/250000000000:ℝ)) (B:=(58792647/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n18748 N d hb hSeed) (by norm_num)

private theorem n18750 : subboxRatio N d hb 8 ![10,10,12]≤(500588099299/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(58792647/100000000000:ℝ)) (P:=(500588099299/500000000000:ℝ)) (n18749 N d hb hSeed) (by norm_num)

private theorem n18984 : subboxTail N d hb 12 ![10,10,16]≤(22587159/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(159810163/200000000000:ℝ)) (B:=(22587159/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n16238 N d hb hSeed) (by norm_num)

private theorem n18985 : subboxRatio N d hb 8 ![10,10,14]≤(1001394951193/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=10) (n:=12) (v:=14)
    (a:=![10,10,12]) (b:=![10,10,14]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(500588099299/500000000000:ℝ)) (P:=(1001394951193/1000000000000:ℝ)) (Y:=(22587159/1000000000000:ℝ)) (E:=(26868783/200000000000:ℝ)) (C:=(16812937899/100000000000:ℝ)) (L:=(759513/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n18750 N d hb hSeed) (n18984 N d hb hSeed) (n16242 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n18987 : subboxTail N d hb 8 ![10,10,14]≤(21796123/31250000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=8) (P:=(1001394951193/1000000000000:ℝ)) (E:=(21796123/31250000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n18985 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n19061 : subboxTail N d hb 10 ![10,12,14]≤(157179223/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,14] (s:=8) (t:=10) (Y:=(905974781/1000000000000:ℝ)) (B:=(157179223/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n16324 N d hb hSeed) (by norm_num)

private theorem n19062 : subboxRatio N d hb 7 ![10,12,12]≤(501869371197/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![7,10,12]) (c₂:=![10,12,14])
    (A:=(1002979796929/1000000000000:ℝ)) (P:=(501869371197/500000000000:ℝ)) (Y:=(157179223/1000000000000:ℝ)) (E:=(905974781/1000000000000:ℝ)) (C:=(173491830343/1000000000000:ℝ)) (L:=(27269311/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n18746 N d hb hSeed) (n19061 N d hb hSeed) (n16324 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n19065 : subboxTail N d hb 7 ![10,12,12]≤(186937773/100000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=7) (P:=(501869371197/500000000000:ℝ)) (E:=(186937773/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n19062 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n19066 : subboxTail N d hb 8 ![10,12,12]≤(38098643/50000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=7) (t:=8) (Y:=(186937773/100000000000:ℝ)) (B:=(38098643/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n19065 N d hb hSeed) (by norm_num)

private theorem n19067 : subboxRatio N d hb 8 ![10,12,12]≤(1001524526323/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![10,12,12] (t:=8) (Y:=(38098643/50000000000:ℝ)) (P:=(1001524526323/1000000000000:ℝ)) (n19066 N d hb hSeed) (by norm_num)

private theorem n19322 : subboxRatio N d hb 8 ![10,10,16]≤(250399524053/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(500588099299/500000000000:ℝ)) (P:=(250399524053/250000000000:ℝ)) (Y:=(22587159/1000000000000:ℝ)) (E:=(159810163/200000000000:ℝ)) (C:=(5653497519/200000000000:ℝ)) (L:=(319241/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n18750 N d hb hSeed) (n18984 N d hb hSeed) (n16238 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n19325 : subboxTail N d hb 8 ![10,10,16]≤(799048617/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(250399524053/250000000000:ℝ)) (E:=(799048617/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n19322 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n19403 : subboxTail N d hb 12 ![10,12,16]≤(33463259/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,16] (s:=8) (t:=12) (Y:=(103843381/100000000000:ℝ)) (B:=(33463259/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n16612 N d hb hSeed) (by norm_num)

private theorem n19404 : subboxRatio N d hb 8 ![10,12,14]≤(500905965989/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,12,12]) (b:=![10,12,14]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(1001524526323/1000000000000:ℝ)) (P:=(500905965989/500000000000:ℝ)) (Y:=(33463259/1000000000000:ℝ)) (E:=(103843381/100000000000:ℝ)) (C:=(35902501019/200000000000:ℝ)) (L:=(6007073/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n19067 N d hb hSeed) (n19403 N d hb hSeed) (n16612 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n19406 : subboxTail N d hb 8 ![10,12,14]≤(905966733/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,14] (t:=8) (P:=(500905965989/500000000000:ℝ)) (E:=(905966733/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n19404 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n19486 : subboxTail N d hb 10 ![12,12,14]≤(219441477/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=10) (Y:=(1183191317/1000000000000:ℝ)) (B:=(219441477/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n16798 N d hb hSeed) (by norm_num)

private theorem n19487 : subboxRatio N d hb 7 ![12,12,12]≤(1004711793387/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(501869371197/500000000000:ℝ)) (P:=(1004711793387/1000000000000:ℝ)) (Y:=(219441477/1000000000000:ℝ)) (E:=(1183191317/1000000000000:ℝ)) (C:=(92732880071/500000000000:ℝ)) (L:=(7949/195312500:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n19062 N d hb hSeed) (n19486 N d hb hSeed) (n16798 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n19491 : subboxTail N d hb 7 ![12,12,12]≤(235590977/100000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=7) (P:=(1004711793387/1000000000000:ℝ)) (E:=(235590977/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n19487 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n19492 : subboxTail N d hb 8 ![12,12,12]≤(992550807/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=7) (t:=8) (Y:=(235590977/100000000000:ℝ)) (B:=(992550807/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n19491 N d hb hSeed) (by norm_num)

private theorem n19493 : subboxRatio N d hb 8 ![12,12,12]≤(250496521693/250000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(992550807/1000000000000:ℝ)) (P:=(250496521693/250000000000:ℝ)) (n19492 N d hb hSeed) (by norm_num)

private theorem n19675 : subboxRatio N d hb 8 ![10,12,16]≤(125259605767/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,12,12]) (b:=![10,12,16]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(1001524526323/1000000000000:ℝ)) (P:=(125259605767/125000000000:ℝ)) (Y:=(33463259/1000000000000:ℝ)) (E:=(103843381/100000000000:ℝ)) (C:=(16112369743/500000000000:ℝ)) (L:=(134793/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n19067 N d hb hSeed) (n19403 N d hb hSeed) (n16612 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n19678 : subboxTail N d hb 8 ![10,12,16]≤(259606047/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,16] (t:=8) (P:=(125259605767/125000000000:ℝ)) (E:=(259606047/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n19675 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n19850 : subboxTail N d hb 12 ![12,12,16]≤(49989751/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(135702333/100000000000:ℝ)) (B:=(49989751/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n17096 N d hb hSeed) (by norm_num)

private theorem n19851 : subboxRatio N d hb 8 ![12,12,14]≤(40094652959/40000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(250496521693/250000000000:ℝ)) (P:=(40094652959/40000000000:ℝ)) (Y:=(49989751/1000000000000:ℝ)) (E:=(135702333/100000000000:ℝ)) (C:=(95965876449/500000000000:ℝ)) (L:=(479731/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n19493 N d hb hSeed) (n19850 N d hb hSeed) (n17096 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n19853 : subboxTail N d hb 8 ![12,12,14]≤(295790911/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(40094652959/40000000000:ℝ)) (E:=(295790911/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n19851 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n20132 : subboxRatio N d hb 8 ![12,12,16]≤(501356987743/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(250496521693/250000000000:ℝ)) (P:=(501356987743/500000000000:ℝ)) (Y:=(49989751/1000000000000:ℝ)) (E:=(135702333/100000000000:ℝ)) (C:=(36837797771/1000000000000:ℝ)) (L:=(230189/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n19493 N d hb hSeed) (n19850 N d hb hSeed) (n17096 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n20135 : subboxTail N d hb 8 ![12,12,16]≤(678495121/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(501356987743/500000000000:ℝ)) (E:=(678495121/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n20132 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n20225 : subboxTail N d hb 12 ![12,14,16]≤(65236253/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(1620538439/1000000000000:ℝ)) (B:=(65236253/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n17404 N d hb hSeed) (by norm_num)

private theorem n20226 : subboxRatio N d hb 8 ![12,14,14]≤(200564889797/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(40094652959/40000000000:ℝ)) (P:=(200564889797/200000000000:ℝ)) (Y:=(65236253/1000000000000:ℝ)) (E:=(36410077/250000000000:ℝ)) (C:=(8025550477/40000000000:ℝ)) (L:=(13088921/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n19851 N d hb hSeed) (n20225 N d hb hSeed) (n17411 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n20432 : subboxRatio N d hb 8 ![12,14,16]≤(1003240964819/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(40094652959/40000000000:ℝ)) (P:=(1003240964819/1000000000000:ℝ)) (Y:=(65236253/1000000000000:ℝ)) (E:=(1620538439/1000000000000:ℝ)) (C:=(628998627/15625000000:ℝ)) (L:=(82067/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n19851 N d hb hSeed) (n20225 N d hb hSeed) (n17404 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n20435 : subboxTail N d hb 8 ![12,14,16]≤(324097333/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(1003240964819/1000000000000:ℝ)) (E:=(324097333/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n20432 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n20747 : subboxTail N d hb 12 ![14,14,16]≤(21348811/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(1939199341/1000000000000:ℝ)) (B:=(21348811/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n17734 N d hb hSeed) (by norm_num)

private theorem n20748 : subboxRatio N d hb 8 ![14,14,16]≤(200775643903/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(200564889797/200000000000:ℝ)) (P:=(200775643903/200000000000:ℝ)) (Y:=(21348811/250000000000:ℝ)) (E:=(1939199341/1000000000000:ℝ)) (C:=(22018170643/500000000000:ℝ)) (L:=(1880247/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n20226 N d hb hSeed) (n20747 N d hb hSeed) (n17734 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n20751 : subboxTail N d hb 8 ![14,14,16]≤(1939117049/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(200775643903/200000000000:ℝ)) (E:=(1939117049/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n20748 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n20859 : subboxTail N d hb 14 ![14,16,16]≤(22838599/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(556866539/250000000000:ℝ)) (B:=(22838599/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n17849 N d hb hSeed) (by norm_num)

private theorem n20860 : subboxRatio N d hb 8 ![14,16,16]≤(100445471063/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(200775643903/200000000000:ℝ)) (P:=(100445471063/100000000000:ℝ)) (Y:=(22838599/1000000000000:ℝ)) (E:=(556866539/250000000000:ℝ)) (C:=(108623248333/500000000000:ℝ)) (L:=(992321/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n20748 N d hb hSeed) (n20859 N d hb hSeed) (n17849 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n20865 : subboxTail N d hb 8 ![14,16,16]≤(1113683183/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(100445471063/100000000000:ℝ)) (E:=(1113683183/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n20860 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n20976 : subboxTail N d hb 14 ![16,16,16]≤(29134051/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(2559935789/1000000000000:ℝ)) (B:=(29134051/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n17972 N d hb hSeed) (by norm_num)

private theorem n20977 : subboxRatio N d hb 8 ![16,16,16]≤(201023918927/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(100445471063/100000000000:ℝ)) (P:=(201023918927/200000000000:ℝ)) (Y:=(29134051/1000000000000:ℝ)) (E:=(2559935789/1000000000000:ℝ)) (C:=(224935119593/1000000000000:ℝ)) (L:=(6553271/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n20860 N d hb hSeed) (n20976 N d hb hSeed) (n17972 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n20985 : subboxTail N d hb 8 ![16,16,16]≤(2559814091/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(201023918927/200000000000:ℝ)) (E:=(2559814091/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n20977 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n21110 : subboxTail N d hb 8 ![8,8,10]≤(201884311/1000000000000:ℝ) :=
  tail_R1 N d hb ![8,8,10] (s:=5) (t:=8) (Y:=(2452782899/500000000000:ℝ)) (B:=(201884311/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n18106 N d hb hSeed) (by norm_num)

private theorem n21111 : subboxRatio N d hb 5 ![8,8,10]≤(504905447749/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=7) (n:=8) (v:=10)
    (a:=![8,8,8]) (b:=![8,8,10]) (c₁:=![5,8,8]) (c₂:=![8,8,10])
    (A:=(201531403717/200000000000:ℝ)) (P:=(504905447749/500000000000:ℝ)) (Y:=(201884311/1000000000000:ℝ)) (E:=(292371309/500000000000:ℝ)) (C:=(119199832287/1000000000000:ℝ)) (L:=(376009/15625000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n3 N d hb hSeed) (n21110 N d hb hSeed) (n18110 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n21222 : subboxTail N d hb 8 ![8,10,10]≤(151033729/500000000000:ℝ) :=
  tail_R1 N d hb ![8,10,10] (s:=5) (t:=8) (Y:=(3155258659/500000000000:ℝ)) (B:=(151033729/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n18230 N d hb hSeed) (by norm_num)

private theorem n21223 : subboxRatio N d hb 5 ![8,10,10]≤(253155133009/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,8,10]) (b:=![8,10,10]) (c₁:=![5,8,10]) (c₂:=![8,10,10])
    (A:=(504905447749/500000000000:ℝ)) (P:=(253155133009/250000000000:ℝ)) (Y:=(151033729/500000000000:ℝ)) (E:=(3155258659/500000000000:ℝ)) (C:=(26366712333/200000000000:ℝ)) (L:=(9955657/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n21111 N d hb hSeed) (n21222 N d hb hSeed) (n18230 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n21408 : subboxTail N d hb 8 ![10,10,10]≤(56922263/125000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(4078050453/500000000000:ℝ)) (B:=(56922263/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n18438 N d hb hSeed) (by norm_num)

private theorem n21409 : subboxRatio N d hb 5 ![10,10,10]≤(254077779153/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(253155133009/250000000000:ℝ)) (P:=(254077779153/250000000000:ℝ)) (Y:=(56922263/125000000000:ℝ)) (E:=(4078050453/500000000000:ℝ)) (C:=(9130047849/62500000000:ℝ)) (L:=(33260991/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n21223 N d hb hSeed) (n21408 N d hb hSeed) (n18438 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n21413 : subboxTail N d hb 5 ![10,10,10]≤(815610083/100000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(254077779153/250000000000:ℝ)) (E:=(815610083/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n21409 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n21420 : subboxTail N d hb 7 ![10,10,10]≤(1191449449/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(815610083/100000000000:ℝ)) (B:=(1191449449/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n21413 N d hb hSeed) (by norm_num)

private theorem n21421 : subboxRatio N d hb 7 ![10,10,10]≤(20047686369/20000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(1191449449/1000000000000:ℝ)) (P:=(20047686369/20000000000:ℝ)) (n21420 N d hb hSeed) (by norm_num)

private theorem n21694 : subboxTail N d hb 10 ![10,10,14]≤(113347393/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=10) (Y:=(21796123/31250000000:ℝ)) (B:=(113347393/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n18987 N d hb hSeed) (by norm_num)

private theorem n21695 : subboxRatio N d hb 7 ![10,10,12]≤(1002979796517/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(20047686369/20000000000:ℝ)) (P:=(1002979796517/1000000000000:ℝ)) (Y:=(113347393/1000000000000:ℝ)) (E:=(21796123/31250000000:ℝ)) (C:=(162510829621/1000000000000:ℝ)) (L:=(9210089/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n21421 N d hb hSeed) (n21694 N d hb hSeed) (n18987 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n21697 : subboxTail N d hb 7 ![10,10,12]≤(744950783/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=7) (P:=(1002979796517/1000000000000:ℝ)) (E:=(744950783/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n21695 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n21698 : subboxTail N d hb 8 ![10,10,12]≤(587926377/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=8) (Y:=(744950783/500000000000:ℝ)) (B:=(587926377/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n21697 N d hb hSeed) (by norm_num)

private theorem n21699 : subboxRatio N d hb 8 ![10,10,12]≤(250294049603/250000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(587926377/1000000000000:ℝ)) (P:=(250294049603/250000000000:ℝ)) (n21698 N d hb hSeed) (by norm_num)

private theorem n21913 : subboxTail N d hb 12 ![10,10,16]≤(11293533/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(799048617/1000000000000:ℝ)) (B:=(11293533/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n19325 N d hb hSeed) (by norm_num)

private theorem n21914 : subboxRatio N d hb 8 ![10,10,14]≤(500697475443/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,10,12]) (b:=![10,10,14]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(250294049603/250000000000:ℝ)) (P:=(500697475443/500000000000:ℝ)) (Y:=(11293533/500000000000:ℝ)) (E:=(799048617/1000000000000:ℝ)) (C:=(84064631331/500000000000:ℝ)) (L:=(1898773/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n21699 N d hb hSeed) (n21913 N d hb hSeed) (n19325 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n21916 : subboxTail N d hb 8 ![10,10,14]≤(697475783/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=8) (P:=(500697475443/500000000000:ℝ)) (E:=(697475783/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n21914 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n21984 : subboxTail N d hb 10 ![10,12,14]≤(78588739/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,14] (s:=8) (t:=10) (Y:=(905966733/1000000000000:ℝ)) (B:=(78588739/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n19406 N d hb hSeed) (by norm_num)

private theorem n21985 : subboxRatio N d hb 7 ![10,12,12]≤(1003738740163/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![7,10,12]) (c₂:=![10,12,14])
    (A:=(1002979796517/1000000000000:ℝ)) (P:=(1003738740163/1000000000000:ℝ)) (Y:=(78588739/500000000000:ℝ)) (E:=(905966733/1000000000000:ℝ)) (C:=(173491445409/1000000000000:ℝ)) (L:=(27268947/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n21695 N d hb hSeed) (n21984 N d hb hSeed) (n19406 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n21988 : subboxTail N d hb 7 ![10,12,12]≤(373875323/200000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=7) (P:=(1003738740163/1000000000000:ℝ)) (E:=(373875323/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n21985 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n21989 : subboxTail N d hb 8 ![10,12,12]≤(38098617/50000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=7) (t:=8) (Y:=(373875323/200000000000:ℝ)) (B:=(38098617/50000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n21988 N d hb hSeed) (by norm_num)

private theorem n21990 : subboxRatio N d hb 8 ![10,12,12]≤(500762262641/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,12,12] (t:=8) (Y:=(38098617/50000000000:ℝ)) (P:=(500762262641/500000000000:ℝ)) (n21989 N d hb hSeed) (by norm_num)

private theorem n22230 : subboxRatio N d hb 8 ![10,10,16]≤(250399523961/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(250294049603/250000000000:ℝ)) (P:=(250399523961/250000000000:ℝ)) (Y:=(11293533/500000000000:ℝ)) (E:=(799048617/1000000000000:ℝ)) (C:=(28267448963/1000000000000:ℝ)) (L:=(319239/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n21699 N d hb hSeed) (n21913 N d hb hSeed) (n19325 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n22233 : subboxTail N d hb 8 ![10,10,16]≤(799048433/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(250399523961/250000000000:ℝ)) (E:=(799048433/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n22230 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n22307 : subboxTail N d hb 12 ![10,12,16]≤(16731397/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,16] (s:=8) (t:=12) (Y:=(259606047/250000000000:ℝ)) (B:=(16731397/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n19678 N d hb hSeed) (by norm_num)

private theorem n22308 : subboxRatio N d hb 8 ![10,12,14]≤(250452982579/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,12,12]) (b:=![10,12,14]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(500762262641/500000000000:ℝ)) (P:=(250452982579/250000000000:ℝ)) (Y:=(16731397/500000000000:ℝ)) (E:=(259606047/250000000000:ℝ)) (C:=(179512089523/1000000000000:ℝ)) (L:=(93859/15625000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n21990 N d hb hSeed) (n22307 N d hb hSeed) (n19678 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n22310 : subboxTail N d hb 8 ![10,12,14]≤(452982951/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,14] (t:=8) (P:=(250452982579/250000000000:ℝ)) (E:=(452982951/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n22308 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n22385 : subboxTail N d hb 10 ![12,12,14]≤(109717531/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=10) (Y:=(295790911/250000000000:ℝ)) (B:=(109717531/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n19853 N d hb hSeed) (by norm_num)

private theorem n22386 : subboxRatio N d hb 7 ![12,12,12]≤(1004711784409/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1003738740163/1000000000000:ℝ)) (P:=(1004711784409/1000000000000:ℝ)) (Y:=(109717531/500000000000:ℝ)) (E:=(295790911/250000000000:ℝ)) (C:=(92732338047/500000000000:ℝ)) (L:=(10174363/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n21985 N d hb hSeed) (n22385 N d hb hSeed) (n19853 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n22390 : subboxTail N d hb 7 ![12,12,12]≤(2355905281/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=7) (P:=(1004711784409/1000000000000:ℝ)) (E:=(2355905281/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n22386 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n22391 : subboxTail N d hb 8 ![12,12,12]≤(198509729/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=7) (t:=8) (Y:=(2355905281/1000000000000:ℝ)) (B:=(198509729/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n22390 N d hb hSeed) (by norm_num)

private theorem n22392 : subboxRatio N d hb 8 ![12,12,12]≤(1001986082443/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(198509729/200000000000:ℝ)) (P:=(1001986082443/1000000000000:ℝ)) (n22391 N d hb hSeed) (by norm_num)

private theorem n22566 : subboxRatio N d hb 8 ![10,12,16]≤(501038422073/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,12,12]) (b:=![10,12,16]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(500762262641/500000000000:ℝ)) (P:=(501038422073/500000000000:ℝ)) (Y:=(16731397/500000000000:ℝ)) (E:=(259606047/250000000000:ℝ)) (C:=(6444918057/200000000000:ℝ)) (L:=(269581/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n21990 N d hb hSeed) (n22307 N d hb hSeed) (n19678 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n22569 : subboxTail N d hb 8 ![10,12,16]≤(1038423193/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,16] (t:=8) (P:=(501038422073/500000000000:ℝ)) (E:=(1038423193/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n22566 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n22733 : subboxTail N d hb 12 ![12,12,16]≤(49987923/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(678495121/500000000000:ℝ)) (B:=(49987923/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n20135 N d hb hSeed) (by norm_num)

private theorem n22734 : subboxRatio N d hb 8 ![12,12,14]≤(200473263439/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1001986082443/1000000000000:ℝ)) (P:=(200473263439/200000000000:ℝ)) (Y:=(49987923/1000000000000:ℝ)) (E:=(678495121/500000000000:ℝ)) (C:=(191930583549/1000000000000:ℝ)) (L:=(9594211/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n22392 N d hb hSeed) (n22733 N d hb hSeed) (n20135 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n22736 : subboxTail N d hb 8 ![12,12,14]≤(591580127/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(200473263439/200000000000:ℝ)) (E:=(591580127/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n22734 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n22998 : subboxRatio N d hb 8 ![12,12,16]≤(250678491839/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1001986082443/1000000000000:ℝ)) (P:=(250678491839/250000000000:ℝ)) (Y:=(49987923/1000000000000:ℝ)) (E:=(678495121/500000000000:ℝ)) (C:=(18418674451/500000000000:ℝ)) (L:=(920711/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n22392 N d hb hSeed) (n22733 N d hb hSeed) (n20135 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n23001 : subboxTail N d hb 8 ![12,12,16]≤(1356986177/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(250678491839/250000000000:ℝ)) (E:=(1356986177/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n22998 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n23086 : subboxTail N d hb 12 ![12,14,16]≤(65233127/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(324097333/200000000000:ℝ)) (B:=(65233127/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n20435 N d hb hSeed) (by norm_num)

private theorem n23087 : subboxRatio N d hb 8 ![12,14,14]≤(250706109537/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(200473263439/200000000000:ℝ)) (P:=(250706109537/250000000000:ℝ)) (Y:=(65233127/1000000000000:ℝ)) (E:=(324097333/200000000000:ℝ)) (C:=(8025486327/40000000000:ℝ)) (L:=(13088189/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n22734 N d hb hSeed) (n23086 N d hb hSeed) (n20435 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n23284 : subboxRatio N d hb 8 ![12,14,16]≤(501620475879/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(200473263439/200000000000:ℝ)) (P:=(501620475879/500000000000:ℝ)) (Y:=(65233127/1000000000000:ℝ)) (E:=(324097333/200000000000:ℝ)) (C:=(40255269241/1000000000000:ℝ)) (L:=(2625977/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n22734 N d hb hSeed) (n23086 N d hb hSeed) (n20435 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n23287 : subboxTail N d hb 8 ![12,14,16]≤(324096027/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(501620475879/500000000000:ℝ)) (E:=(324096027/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n23284 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n23587 : subboxTail N d hb 12 ![14,14,16]≤(85389809/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(1939117049/1000000000000:ℝ)) (B:=(85389809/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n20751 N d hb hSeed) (by norm_num)

private theorem n23588 : subboxRatio N d hb 8 ![14,14,16]≤(1003878198097/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(250706109537/250000000000:ℝ)) (P:=(1003878198097/1000000000000:ℝ)) (Y:=(85389809/1000000000000:ℝ)) (E:=(1939117049/1000000000000:ℝ)) (C:=(5504425909/125000000000:ℝ)) (L:=(150407/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n23087 N d hb hSeed) (n23587 N d hb hSeed) (n20751 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n23591 : subboxTail N d hb 8 ![14,14,16]≤(96955317/50000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1003878198097/1000000000000:ℝ)) (E:=(96955317/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n23588 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n23696 : subboxTail N d hb 14 ![14,16,16]≤(2854601/125000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(1113683183/500000000000:ℝ)) (B:=(2854601/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n20865 N d hb hSeed) (by norm_num)

private theorem n23697 : subboxRatio N d hb 8 ![14,16,16]≤(100445468453/100000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1003878198097/1000000000000:ℝ)) (P:=(100445468453/100000000000:ℝ)) (Y:=(2854601/125000000000:ℝ)) (E:=(1113683183/500000000000:ℝ)) (C:=(108622030957/500000000000:ℝ)) (L:=(124029/25000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n23588 N d hb hSeed) (n23696 N d hb hSeed) (n20865 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n23702 : subboxTail N d hb 8 ![14,16,16]≤(556838329/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(100445468453/100000000000:ℝ)) (E:=(556838329/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n23697 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n23807 : subboxTail N d hb 14 ![16,16,16]≤(7282907/250000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(2559814091/1000000000000:ℝ)) (B:=(7282907/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n20985 N d hb hSeed) (by norm_num)

private theorem n23808 : subboxRatio N d hb 8 ![16,16,16]≤(1005119562629/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(100445468453/100000000000:ℝ)) (P:=(1005119562629/1000000000000:ℝ)) (Y:=(7282907/250000000000:ℝ)) (E:=(2559814091/1000000000000:ℝ)) (C:=(224932448119/1000000000000:ℝ)) (L:=(819081/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n23697 N d hb hSeed) (n23807 N d hb hSeed) (n20985 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n23816 : subboxTail N d hb 8 ![16,16,16]≤(319974761/125000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1005119562629/1000000000000:ℝ)) (E:=(319974761/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n23808 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n24206 : subboxTail N d hb 8 ![10,10,10]≤(455378097/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=8) (Y:=(815610083/100000000000:ℝ)) (B:=(455378097/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n21413 N d hb hSeed) (by norm_num)

private theorem n24207 : subboxRatio N d hb 5 ![10,10,10]≤(203262223321/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=5) (m:=5) (n:=8) (v:=10)
    (a:=![8,10,10]) (b:=![10,10,10]) (c₁:=![5,10,10]) (c₂:=![10,10,10])
    (A:=(253155133009/250000000000:ℝ)) (P:=(203262223321/200000000000:ℝ)) (Y:=(455378097/1000000000000:ℝ)) (E:=(815610083/100000000000:ℝ)) (C:=(73040382497/500000000000:ℝ)) (L:=(3326099/50000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n21223 N d hb hSeed) (n24206 N d hb hSeed) (n21413 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n24211 : subboxTail N d hb 5 ![10,10,10]≤(8156100827/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,10] (t:=5) (P:=(203262223321/200000000000:ℝ)) (E:=(8156100827/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n24207 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n24218 : subboxTail N d hb 7 ![10,10,10]≤(148931181/125000000000:ℝ) :=
  tail_R1 N d hb ![10,10,10] (s:=5) (t:=7) (Y:=(8156100827/1000000000000:ℝ)) (B:=(148931181/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n24211 N d hb hSeed) (by norm_num)

private theorem n24219 : subboxRatio N d hb 7 ![10,10,10]≤(62649019903/62500000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,10] (t:=7) (Y:=(148931181/125000000000:ℝ)) (P:=(62649019903/62500000000:ℝ)) (n24218 N d hb hSeed) (by norm_num)

private theorem n24459 : subboxTail N d hb 10 ![10,10,14]≤(56673681/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=10) (Y:=(697475783/1000000000000:ℝ)) (B:=(56673681/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n21916 N d hb hSeed) (by norm_num)

private theorem n24460 : subboxRatio N d hb 7 ![10,10,12]≤(250744949121/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(62649019903/62500000000:ℝ)) (P:=(250744949121/250000000000:ℝ)) (Y:=(56673681/500000000000:ℝ)) (E:=(697475783/1000000000000:ℝ)) (C:=(20313852603/125000000000:ℝ)) (L:=(4605043/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n24219 N d hb hSeed) (n24459 N d hb hSeed) (n21916 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n24462 : subboxTail N d hb 7 ![10,10,12]≤(29798031/20000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=7) (P:=(250744949121/250000000000:ℝ)) (E:=(29798031/20000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n24460 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n24463 : subboxTail N d hb 8 ![10,10,12]≤(58792637/100000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=8) (Y:=(29798031/20000000000:ℝ)) (B:=(58792637/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n24462 N d hb hSeed) (by norm_num)

private theorem n24464 : subboxRatio N d hb 8 ![10,10,12]≤(500588099199/500000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(58792637/100000000000:ℝ)) (P:=(500588099199/500000000000:ℝ)) (n24463 N d hb hSeed) (by norm_num)

private theorem n24658 : subboxTail N d hb 12 ![10,10,16]≤(11293529/500000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(799048433/1000000000000:ℝ)) (B:=(11293529/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n22233 N d hb hSeed) (by norm_num)

private theorem n24659 : subboxRatio N d hb 8 ![10,10,14]≤(1001394950861/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,10,12]) (b:=![10,10,14]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(500588099199/500000000000:ℝ)) (P:=(1001394950861/1000000000000:ℝ)) (Y:=(11293529/500000000000:ℝ)) (E:=(799048433/1000000000000:ℝ)) (C:=(33625850449/200000000000:ℝ)) (L:=(759509/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n24464 N d hb hSeed) (n24658 N d hb hSeed) (n22233 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n24661 : subboxTail N d hb 8 ![10,10,14]≤(69747577/100000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=8) (P:=(1001394950861/1000000000000:ℝ)) (E:=(69747577/100000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n24659 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n24724 : subboxTail N d hb 10 ![10,12,14]≤(157177297/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,14] (s:=8) (t:=10) (Y:=(452982951/500000000000:ℝ)) (B:=(157177297/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n22310 N d hb hSeed) (by norm_num)

private theorem n24725 : subboxRatio N d hb 7 ![10,12,12]≤(501869369971/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![7,10,12]) (c₂:=![10,12,14])
    (A:=(250744949121/250000000000:ℝ)) (P:=(501869369971/500000000000:ℝ)) (Y:=(157177297/1000000000000:ℝ)) (E:=(452982951/500000000000:ℝ)) (C:=(86745702379/500000000000:ℝ)) (L:=(2726891/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n24460 N d hb hSeed) (n24724 N d hb hSeed) (n22310 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n24728 : subboxTail N d hb 7 ![10,12,12]≤(233672063/125000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=7) (P:=(501869369971/500000000000:ℝ)) (E:=(233672063/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n24725 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n24729 : subboxTail N d hb 8 ![10,12,12]≤(761972289/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=7) (t:=8) (Y:=(233672063/125000000000:ℝ)) (B:=(761972289/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n24728 N d hb hSeed) (by norm_num)

private theorem n24730 : subboxRatio N d hb 8 ![10,12,12]≤(50076226259/50000000000:ℝ) :=
  ratio_from_tail N d hb ![10,12,12] (t:=8) (Y:=(761972289/1000000000000:ℝ)) (P:=(50076226259/50000000000:ℝ)) (n24729 N d hb hSeed) (by norm_num)

private theorem n24941 : subboxRatio N d hb 8 ![10,10,16]≤(500799047907/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,10,12]) (b:=![10,10,16]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(500588099199/500000000000:ℝ)) (P:=(500799047907/500000000000:ℝ)) (Y:=(11293529/500000000000:ℝ)) (E:=(799048433/1000000000000:ℝ)) (C:=(28267445461/1000000000000:ℝ)) (L:=(319239/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n24464 N d hb hSeed) (n24658 N d hb hSeed) (n22233 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n24943 : subboxTail N d hb 8 ![10,10,16]≤(399524209/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,16] (t:=8) (P:=(500799047907/500000000000:ℝ)) (E:=(399524209/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n24941 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n25011 : subboxTail N d hb 12 ![10,12,16]≤(16731373/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,16] (s:=8) (t:=12) (Y:=(1038423193/1000000000000:ℝ)) (B:=(16731373/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n22569 N d hb hSeed) (by norm_num)

private theorem n25012 : subboxRatio N d hb 8 ![10,12,14]≤(1001811930151/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,12,12]) (b:=![10,12,14]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(50076226259/50000000000:ℝ)) (P:=(1001811930151/1000000000000:ℝ)) (Y:=(16731373/500000000000:ℝ)) (E:=(1038423193/1000000000000:ℝ)) (C:=(179512046777/1000000000000:ℝ)) (L:=(3003483/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n24730 N d hb hSeed) (n25011 N d hb hSeed) (n22569 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n25014 : subboxTail N d hb 8 ![10,12,14]≤(45298291/50000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,14] (t:=8) (P:=(1001811930151/1000000000000:ℝ)) (E:=(45298291/50000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n25012 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n25084 : subboxTail N d hb 10 ![12,12,14]≤(54858569/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=10) (Y:=(591580127/500000000000:ℝ)) (B:=(54858569/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n22736 N d hb hSeed) (by norm_num)

private theorem n25085 : subboxRatio N d hb 7 ![12,12,12]≤(251177945843/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(501869369971/500000000000:ℝ)) (P:=(251177945843/250000000000:ℝ)) (Y:=(54858569/250000000000:ℝ)) (E:=(591580127/500000000000:ℝ)) (C:=(92732271583/500000000000:ℝ)) (L:=(40697277/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n24725 N d hb hSeed) (n25084 N d hb hSeed) (n22736 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n25089 : subboxTail N d hb 7 ![12,12,12]≤(1177952381/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=7) (P:=(251177945843/250000000000:ℝ)) (E:=(1177952381/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n25085 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n25090 : subboxTail N d hb 8 ![12,12,12]≤(248137099/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=7) (t:=8) (Y:=(1177952381/500000000000:ℝ)) (B:=(248137099/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n25089 N d hb hSeed) (by norm_num)

private theorem n25091 : subboxRatio N d hb 8 ![12,12,12]≤(200397216389/200000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(248137099/250000000000:ℝ)) (P:=(200397216389/200000000000:ℝ)) (n25090 N d hb hSeed) (by norm_num)

private theorem n25249 : subboxRatio N d hb 8 ![10,12,16]≤(250519210987/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![10,12,12]) (b:=![10,12,16]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(50076226259/50000000000:ℝ)) (P:=(250519210987/250000000000:ℝ)) (Y:=(16731373/500000000000:ℝ)) (E:=(1038423193/1000000000000:ℝ)) (C:=(16112287469/500000000000:ℝ)) (L:=(539161/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n24730 N d hb hSeed) (n25011 N d hb hSeed) (n22569 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n25252 : subboxTail N d hb 8 ![10,12,16]≤(519211547/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,16] (t:=8) (P:=(250519210987/250000000000:ℝ)) (E:=(519211547/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n25249 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n25259 : subboxTail N d hb 11 ![10,12,16]≤(78979561/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,16] (s:=8) (t:=11) (Y:=(519211547/500000000000:ℝ)) (B:=(78979561/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n25252 N d hb hSeed) (by norm_num)

private theorem n25403 : subboxTail N d hb 12 ![12,12,16]≤(24993849/500000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(1356986177/1000000000000:ℝ)) (B:=(24993849/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n23001 N d hb hSeed) (by norm_num)

private theorem n25404 : subboxRatio N d hb 8 ![12,12,14]≤(1002366316401/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(200397216389/200000000000:ℝ)) (P:=(1002366316401/1000000000000:ℝ)) (Y:=(24993849/500000000000:ℝ)) (E:=(1356986177/1000000000000:ℝ)) (C:=(95965219537/500000000000:ℝ)) (L:=(119927/12500000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n25091 N d hb hSeed) (n25403 N d hb hSeed) (n23001 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n25406 : subboxTail N d hb 8 ![12,12,14]≤(1183159857/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1002366316401/1000000000000:ℝ)) (E:=(1183159857/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n25404 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n25647 : subboxRatio N d hb 8 ![12,12,16]≤(501356983201/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(200397216389/200000000000:ℝ)) (P:=(501356983201/500000000000:ℝ)) (Y:=(24993849/500000000000:ℝ)) (E:=(1356986177/1000000000000:ℝ)) (C:=(36837293443/1000000000000:ℝ)) (L:=(1841411/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n25091 N d hb hSeed) (n25403 N d hb hSeed) (n23001 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n25650 : subboxTail N d hb 8 ![12,12,16]≤(13569857/10000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(501356983201/500000000000:ℝ)) (E:=(13569857/10000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n25647 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n25731 : subboxTail N d hb 12 ![12,14,16]≤(16308183/250000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(324096027/200000000000:ℝ)) (B:=(16308183/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n23287 N d hb hSeed) (by norm_num)

private theorem n25732 : subboxRatio N d hb 8 ![12,14,14]≤(1002824436853/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1002366316401/1000000000000:ℝ)) (P:=(1002824436853/1000000000000:ℝ)) (Y:=(16308183/250000000000:ℝ)) (E:=(324096027/200000000000:ℝ)) (C:=(100318477487/500000000000:ℝ)) (L:=(409003/31250000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n25404 N d hb hSeed) (n25731 N d hb hSeed) (n23287 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n25916 : subboxRatio N d hb 8 ![12,14,16]≤(62702559387/62500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1002366316401/1000000000000:ℝ)) (P:=(62702559387/62500000000:ℝ)) (Y:=(16308183/250000000000:ℝ)) (E:=(324096027/200000000000:ℝ)) (C:=(40255187701/1000000000000:ℝ)) (L:=(525191/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n25404 N d hb hSeed) (n25731 N d hb hSeed) (n23287 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n25919 : subboxTail N d hb 8 ![12,14,16]≤(202559919/125000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(62702559387/62500000000:ℝ)) (E:=(202559919/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n25916 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n26204 : subboxTail N d hb 12 ![14,14,16]≤(85389101/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(96955317/50000000000:ℝ)) (B:=(85389101/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n23591 N d hb hSeed) (by norm_num)

private theorem n26205 : subboxRatio N d hb 8 ![14,14,16]≤(1003878195463/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1002824436853/1000000000000:ℝ)) (P:=(1003878195463/1000000000000:ℝ)) (Y:=(85389101/1000000000000:ℝ)) (E:=(96955317/50000000000:ℝ)) (C:=(44035285347/1000000000000:ℝ)) (L:=(3760133/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n25732 N d hb hSeed) (n26204 N d hb hSeed) (n23591 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n26208 : subboxTail N d hb 8 ![14,14,16]≤(1939105023/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1003878195463/1000000000000:ℝ)) (E:=(1939105023/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n26205 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n26303 : subboxTail N d hb 14 ![14,16,16]≤(11418287/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(556838329/250000000000:ℝ)) (B:=(11418287/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n23702 N d hb hSeed) (by norm_num)

private theorem n26304 : subboxRatio N d hb 8 ![14,16,16]≤(1004454681307/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1003878195463/1000000000000:ℝ)) (P:=(1004454681307/1000000000000:ℝ)) (Y:=(11418287/500000000000:ℝ)) (E:=(556838329/250000000000:ℝ)) (C:=(217243744179/1000000000000:ℝ)) (L:=(2480551/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n26205 N d hb hSeed) (n26303 N d hb hSeed) (n23702 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n26309 : subboxTail N d hb 8 ![14,16,16]≤(278418963/125000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(1004454681307/1000000000000:ℝ)) (E:=(278418963/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n26304 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n26409 : subboxTail N d hb 14 ![16,16,16]≤(29131309/1000000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(319974761/125000000000:ℝ)) (B:=(29131309/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n23816 N d hb hSeed) (by norm_num)

private theorem n26410 : subboxRatio N d hb 8 ![16,16,16]≤(50255977933/50000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(1004454681307/1000000000000:ℝ)) (P:=(50255977933/50000000000:ℝ)) (Y:=(29131309/1000000000000:ℝ)) (E:=(319974761/125000000000:ℝ)) (C:=(112466047911/500000000000:ℝ)) (L:=(3276283/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n26304 N d hb hSeed) (n26409 N d hb hSeed) (n23816 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n26418 : subboxTail N d hb 8 ![16,16,16]≤(319974513/125000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(50255977933/50000000000:ℝ)) (E:=(319974513/125000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n26410 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n27010 : subboxTail N d hb 10 ![10,10,14]≤(708421/6250000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=10) (Y:=(69747577/100000000000:ℝ)) (B:=(708421/6250000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n24661 N d hb hSeed) (by norm_num)

private theorem n27011 : subboxRatio N d hb 7 ![10,10,12]≤(1002979796481/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(62649019903/62500000000:ℝ)) (P:=(1002979796481/1000000000000:ℝ)) (Y:=(708421/6250000000:ℝ)) (E:=(69747577/100000000000:ℝ)) (C:=(81255410493/500000000000:ℝ)) (L:=(4605043/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n24219 N d hb hSeed) (n27010 N d hb hSeed) (n24661 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n27013 : subboxTail N d hb 7 ![10,10,12]≤(372475387/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,12] (t:=7) (P:=(1002979796481/1000000000000:ℝ)) (E:=(372475387/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n27011 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n27014 : subboxTail N d hb 8 ![10,10,12]≤(587926369/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,12] (s:=7) (t:=8) (Y:=(372475387/250000000000:ℝ)) (B:=(587926369/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n27013 N d hb hSeed) (by norm_num)

private theorem n27015 : subboxRatio N d hb 8 ![10,10,12]≤(250294049599/250000000000:ℝ) :=
  ratio_from_tail N d hb ![10,10,12] (t:=8) (Y:=(587926369/1000000000000:ℝ)) (P:=(250294049599/250000000000:ℝ)) (n27014 N d hb hSeed) (by norm_num)

private theorem n27186 : subboxTail N d hb 12 ![10,10,16]≤(22587057/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,16] (s:=8) (t:=12) (Y:=(399524209/500000000000:ℝ)) (B:=(22587057/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n24943 N d hb hSeed) (by norm_num)

private theorem n27187 : subboxRatio N d hb 8 ![10,10,14]≤(1001394950859/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![10,10,12]) (b:=![10,10,14]) (c₁:=![8,10,10]) (c₂:=![10,10,16])
    (A:=(250294049599/250000000000:ℝ)) (P:=(1001394950859/1000000000000:ℝ)) (Y:=(22587057/1000000000000:ℝ)) (E:=(399524209/500000000000:ℝ)) (C:=(168129250101/1000000000000:ℝ)) (L:=(474693/125000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n27015 N d hb hSeed) (n27186 N d hb hSeed) (n24943 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n27189 : subboxTail N d hb 8 ![10,10,14]≤(697475769/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![10,10,14] (t:=8) (P:=(1001394950859/1000000000000:ℝ)) (E:=(697475769/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n27187 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n27247 : subboxTail N d hb 10 ![10,12,14]≤(491179/3125000000:ℝ) :=
  tail_R1 N d hb ![10,12,14] (s:=8) (t:=10) (Y:=(45298291/50000000000:ℝ)) (B:=(491179/3125000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n25014 N d hb hSeed) (by norm_num)

private theorem n27248 : subboxRatio N d hb 7 ![10,12,12]≤(501869369961/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![7,10,12]) (c₂:=![10,12,14])
    (A:=(1002979796481/1000000000000:ℝ)) (P:=(501869369961/500000000000:ℝ)) (Y:=(491179/3125000000:ℝ)) (E:=(45298291/50000000000:ℝ)) (C:=(5421606303/31250000000:ℝ)) (L:=(13634453/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n27011 N d hb hSeed) (n27247 N d hb hSeed) (n25014 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n27251 : subboxTail N d hb 7 ![10,12,12]≤(934688247/500000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,12] (t:=7) (P:=(501869369961/500000000000:ℝ)) (E:=(934688247/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n27248 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n27252 : subboxTail N d hb 8 ![10,12,12]≤(190493071/250000000000:ℝ) :=
  tail_R1 N d hb ![10,12,12] (s:=7) (t:=8) (Y:=(934688247/500000000000:ℝ)) (B:=(190493071/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n27251 N d hb hSeed) (by norm_num)

private theorem n27253 : subboxRatio N d hb 8 ![10,12,12]≤(100152452517/100000000000:ℝ) :=
  ratio_from_tail N d hb ![10,12,12] (t:=8) (Y:=(190493071/250000000000:ℝ)) (P:=(100152452517/100000000000:ℝ)) (n27252 N d hb hSeed) (by norm_num)

private theorem n27512 : subboxTail N d hb 12 ![10,12,16]≤(33462741/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,12,16] (s:=8) (t:=12) (Y:=(519211547/500000000000:ℝ)) (B:=(33462741/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n25252 N d hb hSeed) (by norm_num)

private theorem n27513 : subboxRatio N d hb 8 ![10,12,14]≤(200362386027/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=11) (n:=12) (v:=14)
    (a:=![10,12,12]) (b:=![10,12,14]) (c₁:=![8,10,12]) (c₂:=![10,12,16])
    (A:=(100152452517/100000000000:ℝ)) (P:=(200362386027/200000000000:ℝ)) (Y:=(33462741/1000000000000:ℝ)) (E:=(78979561/1000000000000:ℝ)) (C:=(179512044483/1000000000000:ℝ)) (L:=(1201393/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n27253 N d hb hSeed) (n27512 N d hb hSeed) (n25259 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n27515 : subboxTail N d hb 8 ![10,12,14]≤(226491453/250000000000:ℝ) :=
  tail_R3_phi N d hb ![10,12,14] (t:=8) (P:=(200362386027/200000000000:ℝ)) (E:=(226491453/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n27513 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n27578 : subboxTail N d hb 10 ![12,12,14]≤(27429273/125000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=10) (Y:=(1183159857/1000000000000:ℝ)) (B:=(27429273/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n25406 N d hb hSeed) (by norm_num)

private theorem n27579 : subboxRatio N d hb 7 ![12,12,12]≤(1004711783257/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(501869369961/500000000000:ℝ)) (P:=(1004711783257/1000000000000:ℝ)) (Y:=(27429273/125000000000:ℝ)) (E:=(1183159857/1000000000000:ℝ)) (C:=(4636613191/25000000000:ℝ)) (L:=(40697257/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n27248 N d hb hSeed) (n27578 N d hb hSeed) (n25406 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n27583 : subboxTail N d hb 7 ![12,12,12]≤(471180941/200000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=7) (P:=(1004711783257/1000000000000:ℝ)) (E:=(471180941/200000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n27579 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n27584 : subboxTail N d hb 8 ![12,12,12]≤(62034273/62500000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=7) (t:=8) (Y:=(471180941/200000000000:ℝ)) (B:=(62034273/62500000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n27583 N d hb hSeed) (by norm_num)

private theorem n27585 : subboxRatio N d hb 8 ![12,12,12]≤(1001986081889/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(62034273/62500000000:ℝ)) (P:=(1001986081889/1000000000000:ℝ)) (n27584 N d hb hSeed) (by norm_num)

private theorem n27869 : subboxTail N d hb 12 ![12,12,16]≤(6248459/125000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(13569857/10000000000:ℝ)) (B:=(6248459/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n25650 N d hb hSeed) (by norm_num)

private theorem n27870 : subboxRatio N d hb 8 ![12,12,14]≤(1002366316311/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1001986081889/1000000000000:ℝ)) (P:=(1002366316311/1000000000000:ℝ)) (Y:=(6248459/125000000000:ℝ)) (E:=(13569857/10000000000:ℝ)) (C:=(191930422893/1000000000000:ℝ)) (L:=(1918831/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n27585 N d hb hSeed) (n27869 N d hb hSeed) (n25650 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n27872 : subboxTail N d hb 8 ![12,12,14]≤(295789953/250000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1002366316311/1000000000000:ℝ)) (E:=(295789953/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n27870 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n28087 : subboxRatio N d hb 8 ![12,12,16]≤(501356983147/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1001986081889/1000000000000:ℝ)) (P:=(501356983147/500000000000:ℝ)) (Y:=(6248459/125000000000:ℝ)) (E:=(13569857/10000000000:ℝ)) (C:=(575582613/15625000000:ℝ)) (L:=(184141/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n27585 N d hb hSeed) (n27869 N d hb hSeed) (n25650 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n28090 : subboxTail N d hb 8 ![12,12,16]≤(678492823/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(501356983147/500000000000:ℝ)) (E:=(678492823/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n28087 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n28100 : subboxTail N d hb 12 ![12,12,16]≤(49987669/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,16] (s:=8) (t:=12) (Y:=(678492823/500000000000:ℝ)) (B:=(49987669/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n28090 N d hb hSeed) (by norm_num)

private theorem n28167 : subboxTail N d hb 12 ![12,14,16]≤(13046537/200000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(202559919/125000000000:ℝ)) (B:=(13046537/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n25919 N d hb hSeed) (by norm_num)

private theorem n28168 : subboxRatio N d hb 8 ![12,14,14]≤(31338263647/31250000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1002366316311/1000000000000:ℝ)) (P:=(31338263647/31250000000:ℝ)) (Y:=(13046537/200000000000:ℝ)) (E:=(202559919/125000000000:ℝ)) (C:=(200636931167/1000000000000:ℝ)) (L:=(2617617/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n27870 N d hb hSeed) (n28167 N d hb hSeed) (n25919 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n28333 : subboxRatio N d hb 8 ![12,14,16]≤(1003240950011/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1002366316311/1000000000000:ℝ)) (P:=(1003240950011/1000000000000:ℝ)) (Y:=(13046537/200000000000:ℝ)) (E:=(202559919/125000000000:ℝ)) (C:=(40255178149/1000000000000:ℝ)) (L:=(2625953/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n27870 N d hb hSeed) (n28167 N d hb hSeed) (n25919 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n28336 : subboxTail N d hb 8 ![12,14,16]≤(1620479261/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(1003240950011/1000000000000:ℝ)) (E:=(1620479261/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n28333 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n28600 : subboxTail N d hb 12 ![14,14,16]≤(42694507/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(1939105023/1000000000000:ℝ)) (B:=(42694507/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n26208 N d hb hSeed) (by norm_num)

private theorem n28601 : subboxRatio N d hb 8 ![14,14,16]≤(1003878195153/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(31338263647/31250000000:ℝ)) (P:=(1003878195153/1000000000000:ℝ)) (Y:=(42694507/500000000000:ℝ)) (E:=(1939105023/1000000000000:ℝ)) (C:=(44035270389/1000000000000:ℝ)) (L:=(918/244140625:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n28168 N d hb hSeed) (n28600 N d hb hSeed) (n26208 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n28604 : subboxTail N d hb 8 ![14,14,16]≤(484776217/250000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(1003878195153/1000000000000:ℝ)) (E:=(484776217/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n28601 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n28618 : subboxTail N d hb 14 ![14,14,16]≤(8959263/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=14) (Y:=(484776217/250000000000:ℝ)) (B:=(8959263/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n28604 N d hb hSeed) (by norm_num)

private theorem n28692 : subboxTail N d hb 14 ![14,16,16]≤(4567309/200000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(278418963/125000000000:ℝ)) (B:=(4567309/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n26309 N d hb hSeed) (by norm_num)

private theorem n28693 : subboxRatio N d hb 8 ![14,16,16]≤(502227340463/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(1003878195153/1000000000000:ℝ)) (P:=(502227340463/500000000000:ℝ)) (Y:=(4567309/200000000000:ℝ)) (E:=(278418963/125000000000:ℝ)) (C:=(217243704629/1000000000000:ℝ)) (L:=(992219/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n28601 N d hb hSeed) (n28692 N d hb hSeed) (n26309 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n28698 : subboxTail N d hb 8 ![14,16,16]≤(1113675757/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(502227340463/500000000000:ℝ)) (E:=(1113675757/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n28693 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n28712 : subboxTail N d hb 14 ![14,16,16]≤(11418271/500000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=14) (Y:=(1113675757/500000000000:ℝ)) (B:=(11418271/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n28698 N d hb hSeed) (by norm_num)

private theorem n28794 : subboxTail N d hb 14 ![16,16,16]≤(2913127/100000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(319974513/125000000000:ℝ)) (B:=(2913127/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n26418 N d hb hSeed) (by norm_num)

private theorem n28795 : subboxRatio N d hb 8 ![16,16,16]≤(1005119558189/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(502227340463/500000000000:ℝ)) (P:=(1005119558189/1000000000000:ℝ)) (Y:=(2913127/100000000000:ℝ)) (E:=(319974513/125000000000:ℝ)) (C:=(56233013389/250000000000:ℝ)) (L:=(1638139/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n28693 N d hb hSeed) (n28794 N d hb hSeed) (n26418 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n28803 : subboxTail N d hb 8 ![16,16,16]≤(639948967/250000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1005119558189/1000000000000:ℝ)) (E:=(639948967/250000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n28795 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n29374 : subboxTail N d hb 10 ![10,10,14]≤(113347359/1000000000000:ℝ) :=
  tail_R1 N d hb ![10,10,14] (s:=8) (t:=10) (Y:=(697475769/1000000000000:ℝ)) (B:=(113347359/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n27189 N d hb hSeed) (by norm_num)

private theorem n29375 : subboxRatio N d hb 7 ![10,10,12]≤(391788983/390625000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,10]) (b:=![10,10,12]) (c₁:=![7,10,10]) (c₂:=![10,10,14])
    (A:=(62649019903/62500000000:ℝ)) (P:=(391788983/390625000:ℝ)) (Y:=(113347359/1000000000000:ℝ)) (E:=(697475769/1000000000000:ℝ)) (C:=(32502163957/200000000000:ℝ)) (L:=(4605043/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n24219 N d hb hSeed) (n29374 N d hb hSeed) (n27189 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n29591 : subboxTail N d hb 10 ![10,12,14]≤(78588639/500000000000:ℝ) :=
  tail_R1 N d hb ![10,12,14] (s:=8) (t:=10) (Y:=(226491453/250000000000:ℝ)) (B:=(78588639/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n27515 N d hb hSeed) (by norm_num)

private theorem n29592 : subboxRatio N d hb 7 ![10,12,12]≤(1003738739919/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,10,12]) (b:=![10,12,12]) (c₁:=![7,10,12]) (c₂:=![10,12,14])
    (A:=(391788983/390625000:ℝ)) (P:=(1003738739919/1000000000000:ℝ)) (Y:=(78588639/500000000000:ℝ)) (E:=(226491453/250000000000:ℝ)) (C:=(8674570051/50000000000:ℝ)) (L:=(13634453/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n29375 N d hb hSeed) (n29591 N d hb hSeed) (n27515 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n29883 : subboxTail N d hb 10 ![12,12,14]≤(219434173/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=10) (Y:=(295789953/250000000000:ℝ)) (B:=(219434173/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n27872 N d hb hSeed) (by norm_num)

private theorem n29884 : subboxRatio N d hb 7 ![12,12,12]≤(1004711783243/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1003738739919/1000000000000:ℝ)) (P:=(1004711783243/1000000000000:ℝ)) (Y:=(219434173/1000000000000:ℝ)) (E:=(295789953/250000000000:ℝ)) (C:=(46366131349/250000000000:ℝ)) (L:=(20348627/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n29592 N d hb hSeed) (n29883 N d hb hSeed) (n27872 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n29888 : subboxTail N d hb 7 ![12,12,12]≤(1177952349/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=7) (P:=(1004711783243/1000000000000:ℝ)) (E:=(1177952349/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n29884 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n29889 : subboxTail N d hb 8 ![12,12,12]≤(198509673/200000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=7) (t:=8) (Y:=(1177952349/500000000000:ℝ)) (B:=(198509673/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n29888 N d hb hSeed) (by norm_num)

private theorem n29890 : subboxRatio N d hb 8 ![12,12,12]≤(1001986081883/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(198509673/200000000000:ℝ)) (P:=(1001986081883/1000000000000:ℝ)) (n29889 N d hb hSeed) (by norm_num)

private theorem n30141 : subboxRatio N d hb 8 ![12,12,14]≤(1002366316301/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1001986081883/1000000000000:ℝ)) (P:=(1002366316301/1000000000000:ℝ)) (Y:=(49987669/1000000000000:ℝ)) (E:=(678492823/500000000000:ℝ)) (C:=(23991302619/125000000000:ℝ)) (L:=(4797077/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n29890 N d hb hSeed) (n28100 N d hb hSeed) (n28090 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n30143 : subboxTail N d hb 8 ![12,12,14]≤(1183159807/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1002366316301/1000000000000:ℝ)) (E:=(1183159807/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n30141 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n30146 : subboxTail N d hb 10 ![12,12,14]≤(54858543/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,14] (s:=8) (t:=10) (Y:=(1183159807/1000000000000:ℝ)) (B:=(54858543/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n30143 N d hb hSeed) (by norm_num)

private theorem n30335 : subboxRatio N d hb 8 ![12,12,16]≤(501356983141/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,12]) (b:=![12,12,16]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1001986081883/1000000000000:ℝ)) (P:=(501356983141/500000000000:ℝ)) (Y:=(49987669/1000000000000:ℝ)) (E:=(678492823/500000000000:ℝ)) (C:=(36837286487/1000000000000:ℝ)) (L:=(184141/100000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n29890 N d hb hSeed) (n28100 N d hb hSeed) (n28090 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n30337 : subboxTail N d hb 8 ![12,12,16]≤(33924641/25000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,16] (t:=8) (P:=(501356983141/500000000000:ℝ)) (E:=(33924641/25000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n30335 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n30407 : subboxTail N d hb 12 ![12,14,16]≤(1630817/25000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(1620479261/1000000000000:ℝ)) (B:=(1630817/25000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n28336 N d hb hSeed) (by norm_num)

private theorem n30408 : subboxRatio N d hb 8 ![12,14,14]≤(1002824436687/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1002366316301/1000000000000:ℝ)) (P:=(1002824436687/1000000000000:ℝ)) (Y:=(1630817/25000000000:ℝ)) (E:=(1620479261/1000000000000:ℝ)) (C:=(25079616139/125000000000:ℝ)) (L:=(3272021/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n30141 N d hb hSeed) (n30407 N d hb hSeed) (n28336 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n30561 : subboxRatio N d hb 8 ![12,14,16]≤(1003240949991/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,12,14]) (b:=![12,14,16]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1002366316301/1000000000000:ℝ)) (P:=(1003240949991/1000000000000:ℝ)) (Y:=(1630817/25000000000:ℝ)) (E:=(1620479261/1000000000000:ℝ)) (C:=(10063794331/250000000000:ℝ)) (L:=(2625953/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n30141 N d hb hSeed) (n30407 N d hb hSeed) (n28336 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n30563 : subboxTail N d hb 8 ![12,14,16]≤(1620479251/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,16] (t:=8) (P:=(1003240949991/1000000000000:ℝ)) (E:=(1620479251/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n30561 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n30795 : subboxTail N d hb 12 ![14,14,16]≤(21347251/250000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(484776217/250000000000:ℝ)) (B:=(21347251/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n28604 N d hb hSeed) (by norm_num)

private theorem n30796 : subboxRatio N d hb 8 ![14,14,16]≤(501939097559/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(1002824436687/1000000000000:ℝ)) (P:=(501939097559/500000000000:ℝ)) (Y:=(21347251/250000000000:ℝ)) (E:=(484776217/250000000000:ℝ)) (C:=(2752204297/62500000000:ℝ)) (L:=(3760127/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n30408 N d hb hSeed) (n30795 N d hb hSeed) (n28604 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n30799 : subboxTail N d hb 8 ![14,14,16]≤(1939104851/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,16] (t:=8) (P:=(501939097559/500000000000:ℝ)) (E:=(1939104851/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n30796 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n30882 : subboxRatio N d hb 8 ![14,16,16]≤(251113670221/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(501939097559/500000000000:ℝ)) (P:=(251113670221/250000000000:ℝ)) (Y:=(11418271/500000000000:ℝ)) (E:=(1113675757/500000000000:ℝ)) (C:=(217243701293/1000000000000:ℝ)) (L:=(2480547/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n30796 N d hb hSeed) (n28712 N d hb hSeed) (n28698 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n30887 : subboxTail N d hb 8 ![14,16,16]≤(2227351493/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![14,16,16] (t:=8) (P:=(251113670221/250000000000:ℝ)) (E:=(2227351493/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n30882 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n30894 : subboxTail N d hb 12 ![14,16,16]≤(13139933/125000000000:ℝ) :=
  tail_R1 N d hb ![14,16,16] (s:=8) (t:=12) (Y:=(2227351493/1000000000000:ℝ)) (B:=(13139933/125000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n30887 N d hb hSeed) (by norm_num)

private theorem n30963 : subboxTail N d hb 14 ![16,16,16]≤(5826253/200000000000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(639948967/250000000000:ℝ)) (B:=(5826253/200000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n28803 N d hb hSeed) (by norm_num)

private theorem n30964 : subboxRatio N d hb 8 ![16,16,16]≤(125639944767/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(251113670221/250000000000:ℝ)) (P:=(125639944767/125000000000:ℝ)) (Y:=(5826253/200000000000:ℝ)) (E:=(639948967/250000000000:ℝ)) (C:=(562330119/2500000000:ℝ)) (L:=(1310511/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n30882 N d hb hSeed) (n30963 N d hb hSeed) (n28803 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n30972 : subboxTail N d hb 8 ![16,16,16]≤(1279897921/500000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(125639944767/125000000000:ℝ)) (E:=(1279897921/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n30964 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n32031 : subboxRatio N d hb 7 ![12,12,12]≤(502355891621/500000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=12)
    (a:=![10,12,12]) (b:=![12,12,12]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1003738739919/1000000000000:ℝ)) (P:=(502355891621/500000000000:ℝ)) (Y:=(54858543/250000000000:ℝ)) (E:=(1183159807/1000000000000:ℝ)) (C:=(37092905067/200000000000:ℝ)) (L:=(20348627/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n29592 N d hb hSeed) (n30146 N d hb hSeed) (n30143 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n32035 : subboxTail N d hb 7 ![12,12,12]≤(2355904697/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,12] (t:=7) (P:=(502355891621/500000000000:ℝ)) (E:=(2355904697/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n32031 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n32036 : subboxTail N d hb 8 ![12,12,12]≤(248137091/250000000000:ℝ) :=
  tail_R1 N d hb ![12,12,12] (s:=7) (t:=8) (Y:=(2355904697/1000000000000:ℝ)) (B:=(248137091/250000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n32035 N d hb hSeed) (by norm_num)

private theorem n32037 : subboxRatio N d hb 8 ![12,12,12]≤(1001986081881/1000000000000:ℝ) :=
  ratio_from_tail N d hb ![12,12,12] (t:=8) (Y:=(248137091/250000000000:ℝ)) (P:=(1001986081881/1000000000000:ℝ)) (n32036 N d hb hSeed) (by norm_num)

private theorem n32268 : subboxRatio N d hb 8 ![12,12,14]≤(1002366316299/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,12]) (b:=![12,12,14]) (c₁:=![8,12,12]) (c₂:=![12,12,16])
    (A:=(1001986081881/1000000000000:ℝ)) (P:=(1002366316299/1000000000000:ℝ)) (Y:=(49987669/1000000000000:ℝ)) (E:=(33924641/25000000000:ℝ)) (C:=(1499456417/7812500000:ℝ)) (L:=(4797077/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n32037 N d hb hSeed) (n28100 N d hb hSeed) (n30337 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n32270 : subboxTail N d hb 8 ![12,12,14]≤(591579903/500000000000:ℝ) :=
  tail_R3_phi N d hb ![12,12,14] (t:=8) (P:=(1002366316299/1000000000000:ℝ)) (E:=(591579903/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n32268 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n32513 : subboxTail N d hb 12 ![12,14,16]≤(65232679/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,16] (s:=8) (t:=12) (Y:=(1620479251/1000000000000:ℝ)) (B:=(65232679/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n30563 N d hb hSeed) (by norm_num)

private theorem n32514 : subboxRatio N d hb 8 ![12,14,14]≤(250706109171/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![8,12,14]) (c₂:=![12,14,16])
    (A:=(1002366316299/1000000000000:ℝ)) (P:=(250706109171/250000000000:ℝ)) (Y:=(65232679/1000000000000:ℝ)) (E:=(1620479251/1000000000000:ℝ)) (C:=(200636928193/1000000000000:ℝ)) (L:=(3272021/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n32268 N d hb hSeed) (n32513 N d hb hSeed) (n30563 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n32517 : subboxTail N d hb 8 ![12,14,14]≤(1412221159/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![12,14,14] (t:=8) (P:=(250706109171/250000000000:ℝ)) (E:=(1412221159/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n32514 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n32716 : subboxTail N d hb 12 ![14,14,16]≤(85389003/1000000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=12) (Y:=(1939104851/1000000000000:ℝ)) (B:=(85389003/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n30799 N d hb hSeed) (by norm_num)

private theorem n32717 : subboxRatio N d hb 8 ![14,14,14]≤(200675584323/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=14)
    (a:=![12,14,14]) (b:=![14,14,14]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(250706109171/250000000000:ℝ)) (P:=(200675584323/200000000000:ℝ)) (Y:=(85389003/1000000000000:ℝ)) (E:=(1939104851/1000000000000:ℝ)) (C:=(104922910537/500000000000:ℝ)) (L:=(716741/40000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n32514 N d hb hSeed) (n32716 N d hb hSeed) (n30799 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n32723 : subboxTail N d hb 8 ![14,14,14]≤(844482813/500000000000:ℝ) :=
  tail_R3_phi N d hb ![14,14,14] (t:=8) (P:=(200675584323/200000000000:ℝ)) (E:=(844482813/500000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n32717 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n32866 : subboxRatio N d hb 8 ![14,14,16]≤(125484774389/125000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![8,14,14]) (c₂:=![14,14,16])
    (A:=(250706109171/250000000000:ℝ)) (P:=(125484774389/125000000000:ℝ)) (Y:=(85389003/1000000000000:ℝ)) (E:=(1939104851/1000000000000:ℝ)) (C:=(22017634311/500000000000:ℝ)) (L:=(3760127/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n32514 N d hb hSeed) (n32716 N d hb hSeed) (n30799 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n32936 : subboxRatio N d hb 8 ![14,16,16]≤(251113670219/250000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=12) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![8,14,16]) (c₂:=![14,16,16])
    (A:=(125484774389/125000000000:ℝ)) (P:=(251113670219/250000000000:ℝ)) (Y:=(11418271/500000000000:ℝ)) (E:=(13139933/125000000000:ℝ)) (C:=(108621853323/500000000000:ℝ)) (L:=(992219/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n32866 N d hb hSeed) (n28712 N d hb hSeed) (n30894 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n33005 : subboxTail N d hb 14 ![16,16,16]≤(56897/1953125000:ℝ) :=
  tail_R1 N d hb ![16,16,16] (s:=8) (t:=14) (Y:=(1279897921/500000000000:ℝ)) (B:=(56897/1953125000:ℝ)) (by decide) (by norm_num) (by norm_num) (n30972 N d hb hSeed) (by norm_num)

private theorem n33006 : subboxRatio N d hb 8 ![16,16,16]≤(1005119558127/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=8) (m:=8) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![8,16,16]) (c₂:=![16,16,16])
    (A:=(251113670219/250000000000:ℝ)) (P:=(1005119558127/1000000000000:ℝ)) (Y:=(56897/1953125000:ℝ)) (E:=(1279897921/500000000000:ℝ)) (C:=(56233011447/250000000000:ℝ)) (L:=(3276277/500000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n32936 N d hb hSeed) (n33005 N d hb hSeed) (n30972 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n33013 : subboxTail N d hb 8 ![16,16,16]≤(2559795837/1000000000000:ℝ) :=
  tail_R3_phi N d hb ![16,16,16] (t:=8) (P:=(1005119558127/1000000000000:ℝ)) (E:=(2559795837/1000000000000:ℝ)) (by norm_num) (by norm_num) (by norm_num) (n33006 N d hb hSeed) (by norm_num [ContinuumBridge.twoBoxPhi])

private theorem n34271 : subboxRatio N d hb 7 ![12,12,14]≤(1005539387739/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=10) (v:=14)
    (a:=![10,12,12]) (b:=![12,12,14]) (c₁:=![7,12,12]) (c₂:=![12,12,14])
    (A:=(1003738739919/1000000000000:ℝ)) (P:=(1005539387739/1000000000000:ℝ)) (Y:=(54858543/250000000000:ℝ)) (E:=(591579903/500000000000:ℝ)) (C:=(4299636277/125000000000:ℝ)) (L:=(7547897/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)).trans (Equiv.swap (2:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n29592 N d hb hSeed) (n30146 N d hb hSeed) (n32270 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n34492 : subboxTail N d hb 12 ![12,14,14]≤(53070609/1000000000000:ℝ) :=
  tail_R1 N d hb ![12,14,14] (s:=8) (t:=12) (Y:=(1412221159/1000000000000:ℝ)) (B:=(53070609/1000000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n32517 N d hb hSeed) (by norm_num)

private theorem n34493 : subboxRatio N d hb 7 ![12,14,14]≤(1006517558981/1000000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=14)
    (a:=![12,12,14]) (b:=![12,14,14]) (c₁:=![7,12,14]) (c₂:=![12,14,14])
    (A:=(1005539387739/1000000000000:ℝ)) (P:=(1006517558981/1000000000000:ℝ)) (Y:=(53070609/1000000000000:ℝ)) (E:=(1412221159/1000000000000:ℝ)) (C:=(193854407031/1000000000000:ℝ)) (L:=(10287971/1000000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (1:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n34271 N d hb hSeed) (n34492 N d hb hSeed) (n32517 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n34805 : subboxTail N d hb 12 ![14,14,14]≤(34705733/500000000000:ℝ) :=
  tail_R1 N d hb ![14,14,14] (s:=8) (t:=12) (Y:=(844482813/500000000000:ℝ)) (B:=(34705733/500000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n32723 N d hb hSeed) (by norm_num)

private theorem n34806 : subboxRatio N d hb 7 ![14,14,16]≤(12609874773/12500000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=8) (n:=12) (v:=16)
    (a:=![12,14,14]) (b:=![14,14,16]) (c₁:=![7,14,14]) (c₂:=![14,14,14])
    (A:=(1006517558981/1000000000000:ℝ)) (P:=(12609874773/12500000000:ℝ)) (Y:=(34705733/500000000000:ℝ)) (E:=(844482813/500000000000:ℝ)) (C:=(256856419/6250000000:ℝ)) (L:=(713151/250000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)).trans (Equiv.swap (0:Fin 4) 3)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n34493 N d hb hSeed) (n34805 N d hb hSeed) (n32723 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n34820 : subboxTail N d hb 13 ![14,14,16]≤(3911579/100000000000:ℝ) :=
  tail_R1 N d hb ![14,14,16] (s:=8) (t:=13) (Y:=(1939104851/1000000000000:ℝ)) (B:=(3911579/100000000000:ℝ)) (by decide) (by norm_num) (by norm_num) (n30799 N d hb hSeed) (by norm_num)

private theorem n34871 : subboxRatio N d hb 7 ![14,16,16]≤(202013774241/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=13) (n:=14) (v:=16)
    (a:=![14,14,16]) (b:=![14,16,16]) (c₁:=![7,14,16]) (c₂:=![14,14,16])
    (A:=(12609874773/12500000000:ℝ)) (P:=(202013774241/200000000000:ℝ)) (Y:=(8959263/500000000000:ℝ)) (E:=(3911579/100000000000:ℝ)) (C:=(8393833339/40000000000:ℝ)) (L:=(918/244140625:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨(((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)).trans (Equiv.swap (0:Fin 4) 2)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n34806 N d hb hSeed) (n28618 N d hb hSeed) (n34820 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n34930 : subboxRatio N d hb 7 ![16,16,16]≤(202307382987/200000000000:ℝ) :=
  ratio_R2_sharp N d hb (t:=7) (m:=12) (n:=14) (v:=16)
    (a:=![14,16,16]) (b:=![16,16,16]) (c₁:=![7,16,16]) (c₂:=![14,16,16])
    (A:=(202013774241/200000000000:ℝ)) (P:=(202307382987/200000000000:ℝ)) (Y:=(11418271/500000000000:ℝ)) (E:=(13139933/125000000000:ℝ)) (C:=(108621853323/500000000000:ℝ)) (L:=(992219/200000000000:ℝ)) (by decide) (by decide)
    (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by refine ⟨(Equiv.refl (Fin 4)), ?_⟩; funext i; fin_cases i <;> rfl) (by refine ⟨((Equiv.refl (Fin 4)).trans (Equiv.swap (0:Fin 4) 1)), ?_⟩; funext i; fin_cases i <;> rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n34871 N d hb hSeed) (n28712 N d hb hSeed) (n30894 N d hb hSeed)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n34936 : subboxTail N d hb 7 ![16,16,16]≤(5766564509/1000000000000:ℝ) :=
  tail_R3_cap N d hb ![16,16,16] (t:=7) (P:=(202307382987/200000000000:ℝ)) (E:=(5766564509/1000000000000:ℝ)) (C:=(56897/1953125000:ℝ)) (by norm_num) (by norm_num) (n34930 N d hb hSeed) (n33005 N d hb hSeed) (by norm_num)

private theorem n36878 : subboxRatio N d hb 8 ![16,16,16]≤(502561132571/500000000000:ℝ) :=
  ratio_final_sharp N d hb ![16,16,16] (m:=7) (n:=8) (P:=(502561132571/500000000000:ℝ)) (Y:=(2559795837/1000000000000:ℝ)) (E:=(5766564509/1000000000000:ℝ)) (C:=(94229179/62500000000:ℝ)) (L:=(3859319/1000000000000:ℝ)) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (n33013 N d hb hSeed) (n34936 N d hb hSeed) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem small_ratio : subboxRatio N d hb 8 ![16,16,16]≤(502561132571/500000000000:ℝ) :=
  n36878 N d hb hSeed

end TruthMines.Results.YangMills4DMassGap.SubboxThreshold
