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

end TruthMines.Results.YangMills4DMassGap.SubboxThreshold
