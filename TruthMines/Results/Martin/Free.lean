module

public import TruthMines.Results.Martin.Harmonic
public import TruthMines.Results.Martin.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # A conull set on which the auxiliary shift is free -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


abbrev aux : Row := some true

def fixes (g : Γ) := {x : X | ∀ n, x aux (left g n) = x aux n}
def FreePart : Set X := {x | ∀ g : Γ, x ∈ fixes g → g = 1}

theorem measurable_fixes (g : Γ) : MeasurableSet (fixes g) := by
  simp only [fixes,ofPred_forall]
  exact MeasurableSet.iInter fun n => measurableSet_eq_fun
    ((measurable_pi_apply (left g n)).comp (measurable_pi_apply aux))
    ((measurable_pi_apply n).comp (measurable_pi_apply aux))

theorem measurable_free : MeasurableSet FreePart := by
  rw [show FreePart = ⋂ g : Γ, ⋂ (_ : g ≠ 1), (fixes g)ᶜ by
    ext x; simp [FreePart]; exact forall_congr' fun g => not_imp_not.symm]
  exact MeasurableSet.iInter fun g => MeasurableSet.iInter fun _ => (measurable_fixes g).compl

theorem null_fixes {g : Γ} (hg : g ≠ 1) : fair (fixes g) = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  by_contra hn
  have hp : 0 < fair.real (fixes g) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  obtain ⟨n,E,he,s,hs⟩ := (reads_trunc.approx fair (measurable_fixes g)
    (show 0 < fair.real (fixes g) / 3 by positivity)).exists
  let z := spike (aux,n)
  have hz (x : X) : trunc n (x+z) = trunc n x := by
    funext r i
    simp [trunc,cut,z,spike,i.isLt.ne]
  have hl : left g n ≠ n := by
    intro h
    have hh := idx_left g n
    rw [h] at hh
    exact hg (mul_right_cancel (hh.symm.trans (one_mul _).symm))
  let T (x : X) := x+z
  have hs' : fixes g ⊆ Eᶜ ∪ T ⁻¹' Eᶜ := by
    intro x hx
    by_contra h
    obtain ⟨ha,hb⟩ : x ∈ E ∧ T x ∈ E := by simpa using h
    have ht : T x ∈ fixes g := (hs _ hb).mpr (by rw [show trunc n (T x) = _ from hz x]; exact (hs x ha).mp hx)
    have hh := ht n
    simp [T,z,spike,hl,hx n] at hh
  have hh := (measureReal_mono (μ:=fair) hs').trans (measureReal_union_le _ _)
  have he' : fair.real (T ⁻¹' Eᶜ) = fair.real Eᶜ := by
    unfold Measure.real T
    rw [measure_preimage_add_right]
  linarith

theorem ae_free : ∀ᵐ x ∂fair, x ∈ FreePart := by
  apply ae_all_iff.mpr
  intro g
  by_cases h : g = 1
  · exact Eventually.of_forall fun _ _ => h
  · have hh : ∀ᵐ x ∂fair, x ∉ fixes g := ae_iff.mpr (by simpa using null_fixes h)
    exact hh.mono fun _ hx he => False.elim (hx he)

def auxAction (g : Γ) (v : Stream) : Stream := fun i => v (left g i)

theorem aux_mul (g h : Γ) (v : Stream) :
    auxAction h (auxAction g v) = auxAction (g*h) v := by
  funext n
  exact congrArg v (idx.injective (by simp [mul_assoc]))

theorem free_transfer {g : Γ} {x y : X} (hy : y aux = auxAction g (x aux))
    (hx : x ∈ FreePart) : y ∈ FreePart := by
  intro h hh
  have hh' : auxAction h (y aux) = y aux := funext hh
  rw [hy,aux_mul] at hh'
  have he := congrArg (auxAction g⁻¹) hh'
  rw [aux_mul,aux_mul,mul_inv_cancel] at he
  have hz : auxAction 1 (x aux) = x aux := by
    funext i; exact congrArg (x aux) (idx.injective (show idx (left 1 i) = idx i by simp))
  rw [hz] at he
  have hr := hx (g*h*g⁻¹) (congrFun he)
  exact mul_left_cancel (show g*h = g*1 by
    simpa [mul_assoc] using congrArg (fun z => z*g) hr)


theorem free_iff {g : Γ} {x y : X} (hy : y aux = auxAction g (x aux)) :
    y ∈ FreePart ↔ x ∈ FreePart := by
  refine ⟨free_transfer (g:=g⁻¹) ?_,free_transfer hy⟩
  rw [hy,aux_mul,mul_inv_cancel]
  funext i
  exact congrArg (x aux) (idx.injective (show idx i = idx (left 1 i) by simp))

theorem free_child {k : ℕ} (s : Path k) (x : X) :
    child k s x ∈ FreePart ↔ x ∈ FreePart :=
  free_iff (g:=letter s) rfl

theorem free_compare (b : X) (r : Row) (x : X) :
    compareAt b r x ∈ FreePart ↔ x ∈ FreePart := by
  apply free_iff (g:=extra r)
  funext i
  simp [compareAt,auxShift,relabel,auxAction,pattern,aux]

end TruthMines.Results.Martin
