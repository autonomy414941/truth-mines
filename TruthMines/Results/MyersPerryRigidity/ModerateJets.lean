module
public import TruthMines.Results.MyersPerryRigidity.SeriesBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exp

/-! An algebra of families with at most polynomial growth of each spatial derivative. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
namespace Discount

def diffV (v : Vec5) (g : Scalar) : Scalar := fun x => fderiv ℝ g x v

def jets : List Vec5 → Scalar → Scalar
  | [], g => g
  | v::l, g => jets l (diffV v g)

variable {U : Set Vec5} {f g : Scalar}

theorem smooth_diffV (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (v : Vec5) :
    ContDiffOn ℝ ∞ (diffV v f) U :=
  (hf.fderiv_of_isOpen ho (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffOn_const

theorem diffAt (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : Vec5} (hx : x ∈ U) :
    DifferentiableAt ℝ f x := (hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)

theorem jets_congr (ho : IsOpen U) (h : EqOn f g U) (l : List Vec5) :
    EqOn (jets l f) (jets l g) U := by
  induction l generalizing f g with
  | nil => exact h
  | cons v l ih =>
    exact ih fun _ hx => DFunLike.congr_fun (h.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq v

theorem jets_add (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (l : List Vec5) :
    EqOn (jets l (fun x => f x + g x)) (fun x => jets l f x + jets l g x) U := by
  induction l generalizing f g with
  | nil => exact fun _ _ => rfl
  | cons v l ih =>
    apply EqOn.trans _ (ih (smooth_diffV ho hf v) (smooth_diffV ho hg v))
    rw [jets]
    apply jets_congr ho
    intro x hx
    exact DFunLike.congr_fun (fderiv_fun_add (diffAt ho hf hx) (diffAt ho hg hx)) v

structure Moderate (U : Set Vec5) (f : ℕ → Scalar) : Prop where
  smooth : ∀ n, ContDiffOn ℝ ∞ (f n) U
  growth : ∀ l, polynomial U (fun n => jets l (f n))

variable {a b : ℕ → Scalar}

namespace Moderate

theorem derivative (h : Moderate U a) (ho : IsOpen U) (v : Vec5) :
    Moderate U (fun n => diffV v (a n)) :=
  ⟨fun n => smooth_diffV ho (h.smooth n) v,fun l => h.growth (v::l)⟩

theorem add (h : Moderate U a) (k : Moderate U b) (ho : IsOpen U) :
    Moderate U (fun n x => a n x + b n x) :=
  ⟨fun n => (h.smooth n).add (k.smooth n),fun l =>
    ((h.growth l).add (k.growth l)).congr (fun n => jets_add ho (h.smooth n) (k.smooth n) l)⟩

theorem mul (h : Moderate U a) (k : Moderate U b) (ho : IsOpen U) :
    Moderate U (fun n x => a n x * b n x) := by
  refine ⟨fun n => (h.smooth n).mul (k.smooth n),fun l => ?_⟩
  induction l generalizing a b with
  | nil => exact (h.growth []).mul (k.growth [])
  | cons v l ih =>
    have ha := h.derivative ho v
    have hb := k.derivative ho v
    refine ((ih ha k).add (ih h hb)).congr (fun n => ?_)
    apply EqOn.trans _ (jets_add ho ((ha.smooth n).mul (k.smooth n))
      ((h.smooth n).mul (hb.smooth n)) l)
    rw [jets]
    apply jets_congr ho
    intro x hx
    have hd := (diffAt ho (h.smooth n) hx).hasFDerivAt.fun_mul (diffAt ho (k.smooth n) hx).hasFDerivAt
    simp only [diffV,hd.fderiv,_root_.add_apply,
      _root_.smul_apply,smul_eq_mul]
    ring

end Moderate

/-- Integer translates of a fixed smooth function under a compact family of isometries
will have uniformly bounded derivatives of every prescribed order. -/
structure UniformJets (U : Set Vec5) (a : ℕ → Scalar) : Prop where
  smooth : ∀ n, ContDiffOn ℝ ∞ (a n) U
  bounded : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, x ∈ U → |jets l (a n) x| ≤ C

theorem UniformJets.moderate (h : UniformJets U a) : Moderate U a := by
  refine ⟨h.smooth,fun l => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bounded l
  exact ⟨C,0,hC,fun n x hx => by simpa using hb n x hx⟩

def partialSum (a : ℕ → Scalar) (n : ℕ) (x : Vec5) := ∑ i ∈ Finset.range n, a i x

theorem partialSum_smooth (h : ∀ n, ContDiffOn ℝ ∞ (a n) U) (n : ℕ) :
    ContDiffOn ℝ ∞ (partialSum a n) U := ContDiffOn.sum fun i _ => h i

theorem UniformJets.sum (h : UniformJets U a) (ho : IsOpen U) : Moderate U (partialSum a) := by
  refine ⟨partialSum_smooth h.smooth,fun l => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bounded l
  refine ⟨C,1,hC,fun n x hx => ?_⟩
  have he (n) : EqOn (jets l (partialSum a n)) (partialSum (fun i => jets l (a i)) n) U := by
    induction n with
    | zero =>
      have hz : partialSum a 0 = fun y => partialSum a 0 y + partialSum a 0 y := by ext; simp [partialSum]
      intro y hy
      have hh := jets_add ho (partialSum_smooth h.smooth 0) (partialSum_smooth h.smooth 0) l hy
      rw [← hz] at hh
      have hz' : partialSum (fun i => jets l (a i)) 0 y = 0 := by simp [partialSum]
      rw [hz']
      linarith only [hh]
    | succ n ih =>
      intro y hy
      have H (b : ℕ → Scalar) : partialSum b (n+1) = fun z => partialSum b n z + b n z :=
        funext fun _ => Finset.sum_range_succ _ _
      rw [H,H]
      exact (jets_add ho (partialSum_smooth h.smooth n) (h.smooth n) l hy).trans
        (congrArg (· + _) (ih hy))
  dsimp only
  rw [he n hx,pow_one,partialSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
    (Finset.sum_le_sum fun i _ => hb i x hx) ?_)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  linarith

end Discount

end TruthMines.Results.MyersPerryRigidity
