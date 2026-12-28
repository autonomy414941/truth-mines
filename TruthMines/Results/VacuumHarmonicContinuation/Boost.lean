module

public import TruthMines.Results.VacuumHarmonicContinuation.Rotation
public import TruthMines.Results.VacuumHarmonicContinuation.ScalarRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # The lapse formula and the connection cost of an adapted frame -/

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

def logN (g : Sym2Field4) (q : V) := Real.log (admLapse4 g q)

theorem first_rate (h : Region g U) (hp : p ∈ U) (d i : Idx) :
    Rate g p d (fun q => if i = 0 then (admLapse4 g q)⁻¹ else 0)
      (T g 2 p ![d,i] + gamma g p d i 0 * (admLapse4 g p)⁻¹) := by
  have he : slots (gamma g p d) (T g 1 p) ![i] =
      gamma g p d i 0 * (admLapse4 g p)⁻¹ := by
    have hu (x : Idx) : Function.update ![i] 0 x = ![x] := by
      funext k; fin_cases k; simp
    simp [slots,hu,first_T,mul_ite]
  have hh := stepT h hp 1 d ![i]
  simp_rw [he,first_T] at hh
  exact hh

theorem along_lapse (h : Region g U) (hp : p ∈ U) (hn : 0 < admLapse4 g p) (d : Idx) :
    Rate g p d (logN g) (-(admLapse4 g p) * T g 2 p ![d,0]) := by
  have hh := first_rate h hp d 0
  rw [← h.shape_coeff hp,h.shape_zero hp,zero_mul,add_zero] at hh
  simp only [ite_true] at hh
  simpa only [Real.log_inv,neg_neg,inv_inv,neg_mul] using!
    (along_log hh (inv_ne_zero hn.ne')).neg

theorem shape_formula (h : Region g U) (hp : p ∈ U) (hn : 0 < admLapse4 g p)
    (d i : Idx) (hi : i ≠ 0) :
    gamma g p d i 0 = -(admLapse4 g p) * T g 2 p ![d,i] := by
  have hh := (first_rate h hp d i).rate
  simp only [ite_eq_right hi,(Rate.const g p d 0).rate] at hh
  have he := congrArg (fun x => x * admLapse4 g p) hh
  simp only [zero_mul,add_mul,mul_assoc,inv_mul_cancel₀ hn.ne',mul_one] at he
  linarith only [he]

variable {Λ : ℝ} (h : Region g U) (hp : p ∈ U)
  (hn : 0 < admLapse4 g p) (hl : admLapse4 g p ≤ Λ)
include h hp hn hl

theorem gamma_normal (d i : Idx) : |gamma g p d i 0| ≤ Λ * mag g 2 p := by
  obtain rfl|hi := eq_or_ne i 0
  · rw [← h.shape_coeff hp,h.shape_zero hp,abs_zero]
    exact mul_nonneg (hn.le.trans hl) (mag_nn _ _ _)
  rw [shape_formula h hp hn d i hi,neg_mul,abs_neg]
  exact bound_mul (by rw [abs_of_pos hn]; exact hl) (T_bound g 2 p _)

theorem motion_bound (d i j : Idx) : |motion g p d i j| ≤ Λ * mag g 2 p := by
  obtain rfl|hj := eq_or_ne j 0
  · simpa [motion,rotation,spatialPart] using gamma_normal h hp hn hl d i
  obtain rfl|hi := eq_or_ne i 0
  · have he := skew_gamma h hp d 0 j
    simp [sign,hj] at he
    have he' : gamma g p d 0 j = gamma g p d j 0 := by linarith only [he]
    simpa [motion,rotation,spatialPart,he'] using gamma_normal h hp hn hl d j
  simpa only [motion,Pi.sub_apply,rotation,spatialPart,ite_eq_right (not_or.mpr ⟨hi,hj⟩),
    sub_self,abs_zero] using mul_nonneg (hn.le.trans hl) (mag_nn g 2 p)

theorem deform_bound : observerDeformationNorm4 g p ≤ 4 * (Λ * mag g 2 p) := by
  have he : Fits (components g (deform g) p) (Λ * mag g 2 p) := by
    intro I
    have e : I = ![I 0,I 1] := by funext i; fin_cases i <;> rfl
    rw [e]
    change |shape g p (I 0) (I 1)| ≤ _
    rw [h.shape_coeff hp]
    exact gamma_normal h hp hn hl _ _
  rw [← h.deform_norm hp,genObserverNorm4,h.square_norm hp]
  simpa only [show (2:ℝ)^2=4 by norm_num] using! he.size_le

theorem shift_bound (r : ℕ) (d : Idx) :
    size (shiftTerm g r p d) ≤ 2^r * (r*(4*(Λ*mag g 2 p * mag g r p))) :=
  ((T_bound g r p).slotsBound (motion_bound h hp hn hl d)).size_le

theorem delta_bound (r : ℕ) (d : Idx) :
    size (delta g r p d) ≤ mag g (r+1) p + 2^r * (r*(4*(Λ*mag g 2 p * mag g r p))) :=
  (size_add _ _).trans <| add_le_add (cut_size _ _) (shift_bound h hp hn hl r d)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
