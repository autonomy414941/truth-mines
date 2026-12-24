module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.Reconstruction
/-! Exact adjacent transposition on the original absolute arguments and the induced consecutive complex gaps. -/
open Complex
open scoped BigOperators InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality
variable {V : Type*} [AddCommGroup V] {k : ℕ}

def swapRelative (j : Fin k) (r : Fin k→V) : Fin k→V :=
  fun i=>if i=j then -r j else if i.val+1=j.val ∨ i.val=j.val+1 then r i+r j else r i

private def gapRead (X : Fin (k+1)→V) : Fin k→V := fun i=>X i.succ-X i.castSucc
def swapSlots (j : Fin k) (X : Fin (k+1)→V) := fun i=>X (Equiv.swap j.castSucc j.succ i)

private theorem swapRelative_gapRead (j : Fin k) (X : Fin (k+1)→V) :
    swapRelative j (gapRead X)=gapRead (swapSlots j X) := by
  funext i
  by_cases hi : i=j
  · subst i
    simp [swapRelative,gapRead,swapSlots,Equiv.swap_apply_left,Equiv.swap_apply_right]
  · by_cases hL : i.val+1=j.val
    · have h₁ : i.succ=j.castSucc := Fin.ext hL
      have h₂ : i.castSucc≠j.castSucc := by intro h; apply hi; exact Fin.ext (congrArg (fun x : Fin (k+1)=>x.val) h)
      have h₃ : i.castSucc≠j.succ := by intro h; have he := congrArg Fin.val h; simp at he; omega
      simp only [swapRelative,hi,if_false,hL,true_or,if_true,gapRead,swapSlots]
      rw [h₁,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h₂ h₃]
      abel
    · by_cases hR : i.val=j.val+1
      · have h₁ : i.castSucc=j.succ := Fin.ext hR
        have h₂ : i.succ≠j.castSucc := by intro h; have he := congrArg Fin.val h; simp at he; omega
        have h₃ : i.succ≠j.succ := by intro h; apply hi; exact Fin.ext (by simpa using congrArg Fin.val h)
        simp only [swapRelative,hi,if_false,hR,or_true,if_true,gapRead,swapSlots]
        rw [h₁,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne h₂ h₃]
        abel
      · have h₁ : i.succ≠j.castSucc := by intro h; apply hL; exact congrArg Fin.val h
        have h₂ : i.succ≠j.succ := by intro h; apply hi; exact Fin.ext (by simpa using congrArg Fin.val h)
        have h₃ : i.castSucc≠j.castSucc := by intro h; apply hi; exact Fin.ext (congrArg (fun x : Fin (k+1)=>x.val) h)
        have h₄ : i.castSucc≠j.succ := by intro h; apply hR; exact congrArg Fin.val h
        simp only [swapRelative,hi,if_false,hL,hR,or_false,gapRead,swapSlots]
        rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂,Equiv.swap_apply_of_ne_of_ne h₃ h₄]

def swapGapsC (j : Fin k) : ComplexGaps k→L[ℂ]ComplexGaps k :=
  ({ toFun := swapRelative j
     map_add' := by
       intro v w
       funext i
       by_cases hi : i=j
       · simp [swapRelative,hi,add_comm]
       · by_cases h : i.val+1=j.val ∨ i.val=j.val+1
         · simp [swapRelative,hi,h]; abel
         · simp [swapRelative,hi,h]
     map_smul' := by
       intro c v
       funext i
       by_cases hi : i=j
       · simp [swapRelative,hi,add_comm]
       · by_cases h : i.val+1=j.val ∨ i.val=j.val+1 <;> simp [swapRelative,hi,h,smul_add] } :
          ComplexGaps k→ₗ[ℂ]ComplexGaps k).toContinuousLinearMap

theorem swapGapsC_apply (j : Fin k) (w : ComplexGaps k) :
    swapGapsC j w=swapRelative j w := rfl

theorem swapGaps_native_zero (j : Fin k) (s : Fin k→ℝ) (h : s j=0) (r : Tuples k) :
    swapGapsC j (nativeSliceGaps k s r)=nativeSliceGaps k s (swapRelative j r) := by
  funext i μ
  rw [swapGapsC_apply]
  by_cases hi : i=j
  · subst i
    simp only [swapRelative,if_true,Pi.neg_apply,nativeSliceGaps,Pi.add_apply,realGaps,PiLp.neg_apply,Complex.ofReal_neg]
    have h₀ : heightGaps k s j=0 := by funext ν; refine Fin.cases ?_ (fun l=>?_) ν <;> simp [heightGaps,h]
    simp [h₀]
  · by_cases hNear : i.val+1=j.val ∨ i.val=j.val+1
    · simp only [swapRelative,hi,if_false,hNear,if_true,nativeSliceGaps,realGaps,Pi.add_apply,PiLp.add_apply,Complex.ofReal_add]
      have h₀ : heightGaps k s j=0 := by funext ν; refine Fin.cases ?_ (fun l=>?_) ν <;> simp [heightGaps,h]
      simp [h₀,add_assoc,add_comm,add_left_comm]
    · simp [swapRelative,hi,hNear,nativeSliceGaps,realGaps]

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates

theorem swapRelative_gapIncrement {k : ℕ} (j : Fin k) (X : Tuples (k+1)) :
    swapRelative j (gapIncrement X)=gapIncrement (swapSlots j X) :=
  swapRelative_gapRead j X

theorem gapIncrement_lift {k : ℕ} (r : Tuples k) :
    gapIncrement (positiveAbsoluteLift k r)=r :=
  funext fun i=>positiveAbsoluteLift_succ r i

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality
