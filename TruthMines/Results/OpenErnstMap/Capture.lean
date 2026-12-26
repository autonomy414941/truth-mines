module

public import TruthMines.Results.OpenErnstMap.Scalar
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

namespace TruthMines.Results.OpenErnstMap

/-! # Splitting into a central and a displaced disk -/

open Frozen

variable {g : Sym2Field4} {U : Set Vec4} {ψ : Scalar} {p : Vec4} {Z : Height}
  {n k : ℕ}

def jets (g : Sym2Field4) (p : Vec4) (Z : Height) :=
  slice (onDisk g Z).u (0,p)

def normal (g : Sym2Field4) (p : Vec4) (Z : Height) :=
  entry g 2 ∘ diskMap Z p

lemma entry_eq (g : Sym2Field4) (p : Vec4) (Z : Height) (i : Jx) :
    entry g i ∘ diskMap Z p = component (onDisk g Z) (0,p) i.succ := by
  funext w
  exact (state_entry g i (diskMap Z p w)).symm

lemma normal_order (hu : Order k (jets g p Z)) : Order k (normal g p Z) := by
  rw [normal,entry_eq]
  exact mapped hu (proj 3)

lemma each_order (hx : Order n (X g ∘ diskMap Z p))
    (he : ∀ i, Order n (entry g i ∘ diskMap Z p)) : Order n (jets g p Z) := by
  apply order_iff.mpr
  apply vec_bound
  · intro i
    cases i using Fin.cases with
    | zero => exact order_iff.mp hx
    | succ j =>
      have hv := he j
      rw [entry_eq] at hv
      exact order_iff.mp (mapped hv Complex.reCLM)
  · intro i
    cases i using Fin.cases with
    | zero => exact Asymptotics.isBigO_zero _ _
    | succ j =>
      have hv := he j
      rw [entry_eq] at hv
      exact order_iff.mp (mapped hv Complex.imCLM)

lemma discrepancy_order {a z : Plane → ℂ} (ha : ContinuousAt a 0) (hz : Order n z) :
    Order n (fun w => discrepancyTerm (a w) (z w)) :=
  (mapped (mapped hz Complex.reCLM) Complex.ofRealCLM).add
    (left_order ha (mapped (mapped hz Complex.imCLM) Complex.ofRealCLM))

namespace Lifted
variable (h : Lifted g U ψ p Z)
include h

lemma symbol_zero : coefficient (onDisk g Z) (0,p) 0 = symb g p := by
  change symb g (diskMap Z p 0) = _
  rw [disk_zero h.lift]

lemma scalar_cr (hu : Order k (jets g p Z)) (hn : 0 < n) (hb : n ≤ 2*k)
    (hf : Order n (restriction g ψ p Z)) :
    Order n (cr (symb g p) (restriction g ψ p Z)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ha := h.model.coef_smooth
  have hd := discrepancy_order ha.self_of_nhds.continuousAt (h.model.defect_order hu)
  have he : ContinuousAt (rhs g ∘ diskMap Z p) 0 := by
    rw [ContinuousAt,Function.comp_apply,disk_zero h.lift]
    exact (smoothComplex (h.smoothBr h.base) (h.smoothBi h.base)).continuousAt.tendsto.comp
      (disk_limit h.lift)
  rw [← h.symbol_zero]
  apply freeze h.slice_smoothness ha hf
  have hr := left_order he (mapped (mapped hf Complex.reCLM) Complex.ofRealCLM)
  have hg := mul_order hd (normal_order hu)
  apply (hr.add (weaker hg (show m+1 ≤ k+1+k by omega))).congr
  exact h.scalar_disk.mono fun _ hw => hw.symm

lemma catch_normal (hf : Order (k+2) (restriction g ψ p Z))
    (hv : Order (k+1) (normal g p Z)) : Order (k+1) (jets g p Z) := by
  have ha := h.slice_smoothness
  have hc (v : Plane) : Order (k+1) (fun w =>
      Complex.ofReal (along v (heightAt Z p) w) * entry g 2 (diskMap Z p w)) := by
    have hh : ContDiffAt ℝ ∞ (heightAt Z p) 0 := slice_smooth h.lift.smooth.self_of_nhds
    exact left_order (Complex.ofRealCLM.continuous.continuousAt.comp
      (along_smooth hh v).continuousAt) hv
  apply each_order (weaker (mapped hf Complex.reCLM) (Nat.le_succ _))
  intro i
  fin_cases i
  · apply (diff_order (complex_diff ha hf ex) (hc ex)).congr
    filter_upwards [h.graph_derivatives] with w hw
    rw [hw.1,add_sub_cancel_right]
    rfl
  · apply (diff_order (complex_diff ha hf ey) (hc ey)).congr
    filter_upwards [h.graph_derivatives] with w hw
    rw [hw.2,add_sub_cancel_right]
    rfl
  · exact hv

lemma order_of_critical (hd : ∀ i, pderiv4 i (X g) p = 0 ∧ pderiv4 i ψ p = 0)
    (hp : ¬ PrehorizonAt g U p) :
    ∃ k : ℕ, 0 < k ∧ Order k (jets g p Z) ∧ ¬ Order (k+1) (jets g p Z) := by
  apply last_order _ (fun hh => hp (prehorizon_of_flat h.toStationary h.base h.lift
    (k := 0) hh))
  apply one_of_zero h.model.state_smooth
  change state g 0 (diskMap Z p 0) = 0
  rw [disk_zero h.lift,state,pack_zero_iff]
  refine ⟨h.null,fun i => ?_,fun i => ?_⟩
  · simpa only [P,zero_mul,add_zero,Xd] using (hd i.succ).1
  · exact (h.twist p h.base.mem i.succ).symm.trans (hd i.succ).2

end Lifted

def Term (a : ℂ) (F : Plane → ℂ) (n : ℕ) :=
  ∃ b : ℂ, b ≠ 0 ∧ Order (n+1) (fun w => F w - b * lin a w ^ n)

def EitherDisk (a : ℂ) (F V : Plane → ℂ) :=
  (∃ n, 0 < n ∧ Term a F n) ∨ (∃ k, 0 < k ∧ Order (2*k+1) F ∧ Term a V k)

theorem Lifted.either_disk (h : Lifted g U ψ p Z)
    (hd : ∀ i, pderiv4 i (X g) p = 0 ∧ pderiv4 i ψ p = 0)
    (hp : ¬ PrehorizonAt g U p) :
    EitherDisk (symb g p) (restriction g ψ p Z) (normal g p Z) := by
  obtain ⟨k,hk,hu,hn⟩ := h.order_of_critical hd hp
  by_cases he : Order (2*k+1) (restriction g ψ p Z)
  · right
    refine ⟨k,hk,he,?_⟩
    have hv : ¬ Order (k+1) (normal g p Z) :=
      fun hh => hn (h.catch_normal (weaker he (by omega)) hh)
    have hs : DiscSmooth (normal g p Z) := by
      rw [normal,entry_eq]
      exact h.model.comp_smooth _
    apply leading_nonzero hs (normal_order hu) _ hv
    rw [normal,entry_eq,← h.symbol_zero]
    exact h.model.component_cr hk hu _
  left
  obtain ⟨n,hn',hf,hb⟩ := last_order (one_of_zero h.slice_smoothness h.zero)
    (fun hh => he (hh _))
  have hx : n ≤ 2*k := by
    by_contra! hh
    exact he (weaker hf hh)
  exact ⟨n, hn', leading_nonzero h.slice_smoothness hf (h.scalar_cr hu hn' hx hf) hb⟩

end TruthMines.Results.OpenErnstMap
end
