module

public import TruthMines.Results.VacuumCumulativeContinuation.VacuumModes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The vacuum Maxwell system for the uncommuted two-jet -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

variable {g : Sym2Field4} {U : Set V} {p : V} {A : GenTensorVal4 5}

private theorem spatial_sum (i : J) (f : J → ℝ) :
    (∑ k, f k) = f i + f (i+1) + f (i+2) := by
  fin_cases i <;> norm_num [Fin.sum_univ_three] <;> ring

theorem source_zero (hs : ∀ a, Symmetries (row A a)) (hd : Equations eta A) :
    source (fun a => readPair (entries (row A a))) = 0 := by
  apply Prod.ext <;> funext i j
  · have hz : ∑ a, ∑ b, eta a b * entries (row A a) 0 j.succ b i.succ = 0 :=
      hd.div ![0,j.succ,i.succ]
    simp only [eta,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hz
    rw [Fin.sum_univ_succ,spatial_sum i] at hz
    simp only [sign,ite_true,Fin.succ_ne_zero,ite_false,neg_one_mul,one_mul,
      fun a => (hs a).pair_eq 0 j.succ a i.succ] at hz
    have hh := (hs i.succ).left i.succ i.succ 0 j.succ
    have hx := (hs (i+1).succ).left (i+1).succ i.succ 0 j.succ
    change entries (row A 0) 0 i.succ 0 j.succ +
      (entries (row A (i+1).succ) ((i+2)+1).succ ((i+2)+2).succ 0 j.succ -
       entries (row A (i+2).succ) ((i+1)+1).succ ((i+1)+2).succ 0 j.succ) = 0
    have ha : (i+2)+1 = i := by fin_cases i <;> rfl
    have hb : (i+2)+2 = i+1 := by fin_cases i <;> rfl
    have hc : (i+1)+1 = i+2 := by fin_cases i <;> rfl
    have hd' : (i+1)+2 = i := by fin_cases i <;> rfl
    rw [hb,ha,hc,hd']
    linarith only [hz,hh,hx]
  · have hz : entries (row A 0) 0 j.succ (i+1).succ (i+2).succ +
        entries (row A (i+1).succ) 0 j.succ (i+2).succ 0 +
        entries (row A (i+2).succ) 0 j.succ 0 (i+1).succ = 0 :=
      hd.alt ![0,j.succ,0,(i+1).succ,(i+2).succ]
    rw [(hs 0).pair_eq,(hs (i+1).succ).pair_eq,(hs (i+2).succ).pair_eq,
      (hs (i+1).succ).left] at hz
    change entries (row A 0) (i+1).succ (i+2).succ 0 j.succ -
      (entries (row A (i+1).succ) 0 (i+2).succ 0 j.succ -
       entries (row A (i+2).succ) 0 (i+1).succ 0 j.succ) = 0
    linarith only [hz]

theorem Region.maxwell (h : Region g U) (hp : p ∈ U) : source (modesD g p) = 0 :=
  source_zero (h.field_sym_d hp) (h.equations_view hp (h.diff_equations hp))

theorem Region.maxwell_d (h : Region g U) (hp : p ∈ U) (a : Idx) :
    source (modesDD g p a) = 0 :=
  source_zero (h.field_sym_dd hp a) (h.equations_next hp (A := jet g 1)
    (fun _ hq => h.diff_equations hq) (h.diff_jet hp 1) a)

end TruthMines.Results.VacuumCumulativeContinuation
