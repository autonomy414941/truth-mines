module

public import TruthMines.Results.VacuumHarmonicContinuation.TidalRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for curvature and two derivatives from the clock alone -/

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

theorem frame_time (g : Sym2Field4) (p : V) (i : Idx) :
    adapted g p i 0 = if i = 0 then (admLapse4 g p)⁻¹ else 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  simp only [Fin.succ_ne_zero,ite_false]
  exact (congrFun (initLorentzFrame4_spatialIdx4 g p j) 0).trans (spatialEmbed4_zero _)

theorem first_T (g : Sym2Field4) (p : V) (i : Idx) :
    T g 1 p ![i] = if i = 0 then (admLapse4 g p)⁻¹ else 0 := by
  change (∑ j, adapted g p i j * jetTime g 1 p (Fin.cons j Fin.elim0)) = _
  simp [firstJet,frame_time]

theorem recover_clock {W : Arr 4} {c Λ : ℝ} (hs : Symmetries W) (hr : crossTr W = 0)
    (hn : 0 < admLapse4 g p) (hl : admLapse4 g p ≤ Λ)
    (hc : Fits (twist W (T g 1 p)) c) : Fits W (Λ*c) := by
  apply recover_fits hs hr
  intro i j k
  have he := hc ![j,k,i]
  rw [twist_one] at he
  simp [first_T,mul_ite,bend,sign] at he
  rw [abs_of_pos hn,← div_eq_mul_inv,div_le_iff₀ hn] at he
  exact he.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hl hc.nn)

def mag (g : Sym2Field4) (n : ℕ) (p : V) := size (T g n p)

theorem mag_nn (g : Sym2Field4) (n : ℕ) (p : V) : 0 ≤ mag g n p := size_nn _

theorem T_bound (g : Sym2Field4) (n : ℕ) (p : V) : Fits (T g n p) (mag g n p) := fits_size _

def W₀ (Λ s : ℝ) := Λ * (2*s)
def W₁ (Λ y s j : ℝ) := Λ * (2*j + 4*(W₀ Λ s*y))
def W₂ (Λ y s j l : ℝ) := Λ * (2*l + 4*(W₀ Λ s*s) + 4*(W₁ Λ y s j*y) + 4*(W₁ Λ y s j*y))

variable {Λ : ℝ} (h : Region g U) (hp : p ∈ U)
  (hn : 0 < admLapse4 g p) (hl : admLapse4 g p ≤ Λ)
include h hp hn hl

theorem recover_zero : Fits (field g 0 p) (W₀ Λ (mag g 3 p)) := by
  refine recover_clock (h.field_sym hp) (ricci_zero h hp) hn hl ?_
  rw [← commute h hp 1]
  exact (T_bound g 3 p).swap

theorem recover_one (a : Idx) :
    Fits (row (field g 1 p) a) (W₁ Λ (mag g 2 p) (mag g 3 p) (mag g 4 p)) := by
  refine recover_clock (h.field_sym_d hp a) (ricci_row h hp a) hn hl ?_
  rw [eq_sub_of_add_eq (firstCommute h hp 1 a).symm]
  have hh := ((T_bound g 4 p).cut a).swap.sub
    ((recover_zero h hp hn hl).act ((T_bound g 2 p).cut a))
  norm_num at hh
  exact hh

theorem recover_two (a b : Idx) :
    Fits (slice (field g 2 p) a b)
      (W₂ Λ (mag g 2 p) (mag g 3 p) (mag g 4 p) (mag g 5 p)) := by
  refine recover_clock (h.field_sym_dd hp a b) (ricci_slice h hp a b) hn hl ?_
  have he := eq_sub_of_add_eq (secondCommute h hp 1 a b).symm
  have he' := eq_sub_of_add_eq (eq_sub_of_add_eq he)
  rw [he']
  have hh := (((((T_bound g 5 p).cut a).cut b).swap.sub
    ((recover_zero h hp hn hl).act (((T_bound g 3 p).cut a).cut b))).sub
    ((recover_one h hp hn hl a).act ((T_bound g 2 p).cut b))).sub
    ((recover_one h hp hn hl b).act ((T_bound g 2 p).cut a))
  norm_num at hh
  exact hh

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
