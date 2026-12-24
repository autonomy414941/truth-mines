module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.NullChart
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Real structure and positivity of the simultaneous periods

The normalizations are explicit. The two lattice forms have
positive Hermitian norms on the marked period near the origin.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Tilt

open Filter
open scoped ComplexConjugate Topology

variable {u : ℝ}

def xCoord (u : ℝ) : ℂ := (↑(Real.sqrt (2+8*u)) : ℂ)⁻¹

def yCoord (u : ℝ) : ℂ := Complex.I * (↑(Real.sqrt (22+110*u)) : ℂ)⁻¹

theorem left_unit (hp : 1 < u) : (2+8*(u:ℂ))*xCoord u^2 = 1 := by
  have h : 0 < 2+8*u := by positivity
  unfold xCoord
  rw [inv_pow, ← Complex.ofReal_pow,Real.sq_sqrt h.le]
  push_cast
  apply mul_inv_cancel₀
  exact_mod_cast h.ne'

theorem right_unit (hp : 1 < u) : (22+110*(u:ℂ))*yCoord u^2 = -1 := by
  have h : 0 < 22+110*u := by positivity
  unfold yCoord
  rw [mul_pow,Complex.I_sq,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt h.le]
  push_cast
  rw [neg_one_mul,mul_neg,mul_inv_cancel₀]
  exact_mod_cast h.ne'

def period (u : ℝ) (p : ℂ × ℂ) : Fin 8 → ℂ :=
  place (u:ℂ) (line (u:ℂ) (xCoord u) (yCoord u) p.1 p.2)

theorem conjugate_origin (u : ℝ) :
    (fun i => conj (period u 0 i)) = place (u:ℂ) (frame (u:ℂ) (xCoord u) (-yCoord u) 0 0) := by
  funext i
  fin_cases i <;> simp [period,line,place,frame,correction,xCoord,yCoord,map_ofNat]

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem analytic_coord (u : ℝ) (p : ℂ × ℂ) (i : Fin 8) :
    AnalyticAt ℂ (fun z => period u z i) p := by
  fin_cases i <;> simp [period,line,place,frame,correction] <;> fun_prop

theorem period_null (hu : u^2 = u+1) (hp : 1 < u) (z : ℂ × ℂ) :
    period u z ⬝ᵥ scalar ℂ eight *ᵥ period u z = 0 ∧
    period u z ⬝ᵥ scalar ℂ scaled *ᵥ period u z = 0 :=
  both_null (by exact_mod_cast hu) (left_unit hp) (right_unit hp) _ _

def value (u : ℝ) (g : Sq 8) (p : ℂ × ℂ) : ℝ :=
  (period u p ⬝ᵥ scalar ℂ g *ᵥ (fun i => conj (period u p i))).re

theorem value_continuous (u : ℝ) (g : Sq 8) : Continuous (value u g) := by
  have hc (i : Fin 8) : Continuous (fun z => period u z i) :=
    continuous_iff_continuousAt.mpr fun z => (analytic_coord u z i).continuousAt
  unfold value mulVec dotProduct
  fun_prop

theorem period_pos (hu : u^2 = u+1) (hp : 1 < u) :
    ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), 0 < value u eight z ∧ 0 < value u scaled z := by
  have hc : (u:ℂ)^2 = u+1 := by exact_mod_cast hu
  have he := normalized hc (left_unit hp) (right_unit hp) 0 0
  have ha : 0 < value u eight 0 := by
    unfold value
    rw [conjugate_origin]
    unfold period
    rw [place_pair hc]
    simp only [Prod.fst_zero,Prod.snd_zero,he]
    simp; linarith
  have hb : 0 < value u scaled 0 := by
    unfold value
    rw [conjugate_origin]
    unfold period
    rw [place_pair_scaled hc]
    simp only [Prod.fst_zero,Prod.snd_zero,he]
    simp; nlinarith
  exact ((value_continuous u eight).continuousAt.eventually
    (lt_mem_nhds ha)).and ((value_continuous u scaled).continuousAt.eventually
      (lt_mem_nhds hb))

end Tilt

end Bend

end

end TruthMines.ElevenTwist
