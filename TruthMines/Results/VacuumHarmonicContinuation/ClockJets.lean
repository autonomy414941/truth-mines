module

public import TruthMines.Results.VacuumHarmonicContinuation.TraceStep
public import TruthMines.Results.VacuumShrinkingEndContinuation.ChartPullback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The harmonic clock and its iterated derivatives -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

def jetTime (g : Sym2Field4) : (n : ℕ) → Field n
  | 0 => fun p _ => p 0
  | n+1 => covDerivGen4 g (jetTime g n)

def T (g : Sym2Field4) (n : ℕ) : Field n := components g (jetTime g n)

theorem smooth_time (h : Region g U) (n : ℕ) (I : Fin n → Idx) :
    ContDiffOn ℝ ∞ (fun q => jetTime g n q I) U := by
  induction n with
  | zero => exact (coordCLM4 0).contDiff.contDiffOn
  | succ n ih =>
    exact contDiffOn_infty.mpr fun k =>
      contDiffOn_covDerivGen4 h.domain (fun i j => (h.smooth i j).of_le (by simp))
        h.vacuum.lorentzian (A := jetTime g n) (fun K => (ih K).of_le (by simp)) I

theorem smooth_T (h : Region g U) (n : ℕ) (I : Fin n → Idx) :
    ContDiffOn ℝ ∞ (fun q => T g n q I) U := smooth_view h.axes (smooth_time h n) I

theorem stepT (h : Region g U) (hp : p ∈ U) (n : ℕ) (d : Idx) :
    Step g p d (T g n) (row (T g (n+1) p) d) :=
  step_components h hp d (smooth_time h n)

theorem stepW (h : Region g U) (hp : p ∈ U) (n : ℕ) (d : Idx) :
    Step g p d (field g n) (row (field g (n+1) p) d) :=
  step_components h hp d (A := jet g n) (fun I => contDiffOn_infty.mpr fun k => h.reg n k I)

theorem firstJet (g : Sym2Field4) (p : V) (I : Fin 1 → Idx) :
    jetTime g 1 p I = if 0 = I 0 then 1 else 0 := by
  change covDerivGen4 g (jetTime g 0) p I = _
  simp [covDerivGen4,jetTime,pderivE4_coord_self]

theorem secondJet (g : Sym2Field4) (p : V) (i j : Idx) :
    jetTime g 2 p (Fin.cons i ![j]) = -christoffel4 g p 0 i j := by
  change covDerivGen4 g (jetTime g 1) p (Fin.cons i ![j]) = _
  rw [covDerivGen4_cons]
  simp [firstJet,pderivE4_const]

theorem harmonic (h : Region g U) (hp : p ∈ U) (hw : waveTime g U) :
    tr (T g 2 p) = 0 := by
  funext I
  have he : traceHead2Val4 (inverseForm g p) (jetTime g 2 p) I = 0 := by
    change (∑ i, ∑ j, inverseForm g p i j *
      jetTime g 2 p (Fin.cons i (Fin.cons j I))) = 0
    have hi (j : Idx) : Fin.cons j I = ![j] := by
      funext x
      refine Fin.cases ?_ (fun k => Fin.elim0 k) x
      simp
    simp_rw [hi,secondJet,mul_neg,Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr (hw p hp)
  have hz := h.view_trace hp (jetTime g 2 p) I
  have hi : I = Fin.elim0 := Subsingleton.elim _ _
  rw [hi] at he hz ⊢
  change traceHead2Val4 (inverseForm g p) (jetTime g 2 p) Fin.elim0 = _ at hz
  rw [he] at hz
  simp only [traceHead2Val4,eta,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true] at hz
  exact hz.symm

theorem commute (h : Region g U) (hp : p ∈ U) (n : ℕ) :
    curl (T g (n+2) p) = twist (field g 0 p) (T g n p) := by
  funext M
  have he (i j : Idx) (I : Fin n → Idx) :
      curl (T g (n+2) p) (Fin.cons i (Fin.cons j I)) =
        twist (field g 0 p) (T g n p) (Fin.cons i (Fin.cons j I)) := by
    rw [curl_head,twist_head]
    exact h.commute_slots hp (A := jetTime g n)
      (fun K => (smooth_time h n K).of_le (by simp)) i j I
  simpa only [Fin.cons_self_tail] using he (M 0) (Fin.tail M 0) (Fin.tail (Fin.tail M))

theorem firstCommute (h : Region g U) (hp : p ∈ U) (n : ℕ) (d : Idx) :
    curl (row (T g (n+3) p) d) =
      twist (row (field g 1 p) d) (T g n p) + twist (field g 0 p) (row (T g (n+1) p) d) :=
  ((stepT h hp (n+2) d).alt).unique
    ((stepW h hp 0 d).act (stepT h hp n d) (skew_gamma h hp d))
    ((h.domain.eventually_mem hp).mono fun _ hq => commute h hq n)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
