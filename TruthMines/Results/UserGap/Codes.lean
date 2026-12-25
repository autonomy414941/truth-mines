module

public import TruthMines.Results.UserGap.Reweight

/-!
# Codebooks with independently chosen message indices and global sign changes
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder
open TruthMines.Core.InformationTheory.ExponentialPacking

abbrev Books {h : ℕ} (R : Fin h → Type) (n : ℕ) := (i : Fin h) → R i → Word n
abbrev Messages {h : ℕ} (R : Fin h → Type) := (i : Fin h) → R i

variable {h n : ℕ} {R : Fin h → Type} (X : Books R n)

def column (z : Messages R) (j : Fin n) : Word h := fun i ↦ X i (z i) j

def readout (z : Messages R) (j : Fin n) := count (column X z j)

def Decodes : Prop := Injective (fun z : Messages R ↦ fun j : Fin n ↦
  ∑ i, (X i (z i) j).toNat)

def orient (s : Word h) : Books R n := fun i a j ↦ s i ^^ X i a j

theorem column_orient (s : Word h) (z : Messages R) (j : Fin n) :
    column (orient X s) z j = swap s (column X z j) := rfl

variable {X}

theorem Decodes.inj (hd : Decodes X) : Injective (readout X) := by
  intro z w e
  apply hd
  funext j
  have he := congrArg Fin.val (congrFun e j)
  rw [readout,readout,count_sum,count_sum] at he
  exact he

private def mix (s : Word h) (z w : Messages R) : Messages R :=
  fun i ↦ if s i then w i else z i

theorem Decodes.orient (hd : Decodes X) (s : Word h) : Decodes (orient X s) := by
  intro z w e
  have he : mix s z w = mix s w z := by
    apply hd
    funext j
    have hh (i : Fin h) :
        (X i (mix s z w i) j).toNat + (UserGap.orient X s i (w i) j).toNat =
        (X i (mix s w z i) j).toNat + (UserGap.orient X s i (z i) j).toNat := by
      unfold mix UserGap.orient
      cases s i <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
        cases X i (z i) j <;> cases X i (w i) j <;> rfl
    have hsum := sum_congr (s₁ := univ) rfl (fun i _ ↦ hh i)
    have h' := congrFun e j
    dsimp only at h'
    rw [sum_add_distrib,sum_add_distrib,← h'] at hsum
    exact Nat.add_right_cancel hsum
  funext i
  have hi := congrFun he i
  unfold mix at hi
  cases hs : s i <;> simp [hs] at hi <;> first | exact hi | exact hi.symm

variable (X)

def constants (z : Messages R) := ∑ j, flag (column X z j)

def dev (z : Messages R) := constants X z - n*q h

def tilt (t : ℝ) (z : Messages R) := exp (t*dev X z)

variable [∀ i, Fintype (R i)]

def partition (t : ℝ) := ∑ z, tilt X t z

theorem partition_pos [∀ i, Nonempty (R i)] (t : ℝ) : 0 < partition X t :=
  sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty

theorem exists_above {A : Type} [Fintype A] (p : Law A) (f : A → ℝ) :
    ∃ a, p.mean f ≤ f a := by
  have hn : Nonempty A := by by_contra! h; simpa using p.total
  obtain ⟨a,_,he⟩ := exists_max_image univ f univ_nonempty
  exact ⟨a,p.mean_le fun i _ ↦ he i (mem_univ i)⟩

/-- Average over sign choices first, so that Jensen gives a lower bound
on at least one centered partition sum. -/
theorem favorable (t : ℝ) :
    ∃ s, (Fintype.card (Messages R):ℝ) ≤ partition (orient X s) t := by
  obtain ⟨s,hs⟩ := exists_above (U h) (fun u ↦ partition (orient X u) t)
  refine ⟨s,le_trans ?_ hs⟩
  have he (z : Messages R) : (U h).mean (fun u ↦ dev (orient X u) z) = 0 := by
    simp only [dev,constants,column_orient,Law.sub,Law.sum_mean,mean_flag,Law.const]
    simp
  unfold partition
  rw [Law.sum_mean]
  rw [show (Fintype.card (Messages R):ℝ) = ∑ _ : Messages R, (1:ℝ) by simp]
  exact sum_le_sum fun z _ ↦ by
    have hh := (U h).mono (f := fun u ↦ t*dev (orient X u) z+1)
      (g := fun u ↦ tilt (orient X u) t z) (fun u _ ↦ add_one_le_exp _)
    rwa [Law.add,Law.mul,he,Law.const,mul_zero,zero_add] at hh

end TruthMines.Results.UserGap
