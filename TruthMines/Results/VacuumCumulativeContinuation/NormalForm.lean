module

public import TruthMines.Results.VacuumCumulativeContinuation.ModeRate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The timelike covector and its covariant derivatives -/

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

variable {g : Sym2Field4} {U : Set V} {p : V}

def normalForm (g : Sym2Field4) : GenTensorField4 1 :=
  fun p I => loweredVecField4 g (admObserverVec4 g) p (I 0)

def deform (g : Sym2Field4) := covDerivGen4 g (normalForm g)

def shape (g : Sym2Field4) (p : V) : Axes :=
  fun i j => components g (deform g) p (Fin.cons i ![j])

def spatialShape (g : Sym2Field4) (p : V) : A3 := fun i j => shape g p i.succ j.succ

def derivativeShape (g : Sym2Field4) (p : V) (a i j : Idx) :=
  row (row (components g (covDerivGen4 g (deform g)) p) a) i ![j]

theorem Region.normal_reg (h : Region g U) (m : ℕ) (I : Fin 1 → Idx) :
    ContDiffOn ℝ m (fun q => normalForm g q I) U :=
  ContDiffOn.sum (s := Finset.univ) (n := m) fun k _ => ((h.smooth (I 0) k).of_le (by simp)).mul
    ((h.axes 0 k).of_le (by simp))

theorem Region.deform_reg (h : Region g U) (m : ℕ) (I : Fin 2 → Idx) :
    ContDiffOn ℝ m (fun q => deform g q I) U :=
  contDiffOn_covDerivGen4 h.domain (fun i j => (h.smooth i j).of_le (by simp))
    h.vacuum.lorentzian (h.normal_reg (m+1)) I

theorem Region.normal_components (h : Region g U) (hp : p ∈ U) (I : Fin 1 → Idx) :
    components g (normalForm g) p I = if I 0 = 0 then (-1:ℝ) else 0 := by
  change dotProduct (adapted g p (I 0)) ((g p).mulVec (adapted g p 0)) = _
  rw [h.ortho p hp]
  by_cases h0 : I 0 = 0 <;> simp [minkowskiMetric4,h0]

theorem Region.shape_coeff (h : Region g U) (hp : p ∈ U) (i j : Idx) :
    shape g p i j = gamma g p i j 0 := by
  have hr := h.rate hp (normalForm g)
    (fun K => differentiableAt_of_contDiffOn h.domain (le_refl 1) (h.normal_reg 1 K) hp) i ![j]
  have hr₀ : derivAlong g p i (fun q => components g (normalForm g) q ![j]) = 0 := by
    have he : (fun q => components g (normalForm g) q ![j]) =ᶠ[𝓝 p]
        fun _ => if j = 0 then (-1:ℝ) else 0 :=
      (h.domain.eventually_mem hp).mono fun q hq => h.normal_components hq _
    unfold derivAlong pderivE4
    simp only [he.fderiv_eq,fderiv_const_apply,zero_apply,
      mul_zero,Finset.sum_const_zero]
  rw [hr₀] at hr
  have hs : slots (gamma g p i) (components g (normalForm g) p) ![j] =
      -gamma g p i j 0 := by
    simp [slots,h.normal_components hp]
  rw [hs,← sub_eq_add_neg,eq_comm,sub_eq_zero] at hr
  exact hr

theorem Region.shape_zero (h : Region g U) (hp : p ∈ U) (i : Idx) :
    shape g p i 0 = 0 := by
  rw [h.shape_coeff hp,h.generate' hp]
  simp [generator]

theorem Region.shape_push (h : Region g U) (hp : p ∈ U) (i : Idx) (j : J) :
    shape g p i j.succ = pushAt g p i j := by
  rw [h.shape_coeff hp,h.generate' hp]
  fin_cases j <;> simp [generator]

theorem Region.normal_curl (h : Region g U) (hp : p ∈ U) (a b c : Idx) :
    derivativeShape g p a b c - derivativeShape g p b a c = -wedge g p 0 c a b := by
  have he := h.commute_slots hp (h.normal_reg 2) a b ![c]
  refine he.trans ?_
  simp [slots,h.normal_components hp,bend,sign]

theorem Region.magnetic (h : Region g U) (hp : p ∈ U) (i j : J) :
    derivativeShape g p (i+2).succ (i+1).succ j.succ -
      derivativeShape g p (i+1).succ (i+2).succ j.succ = (modes g p).2 i j := by
  have hw : wedge g p 0 j.succ (i+1).succ (i+2).succ = (modes g p).2 i j :=
    (h.field_sym hp).pair_eq _ _ _ _
  rw [← neg_sub, h.normal_curl hp, neg_neg,hw]

end TruthMines.Results.VacuumCumulativeContinuation
