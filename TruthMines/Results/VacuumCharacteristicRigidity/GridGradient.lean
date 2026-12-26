module
public import TruthMines.Results.VacuumCharacteristicRigidity.GridBend
public import TruthMines.Results.VacuumCharacteristicRigidity.VacuumEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Interpolation of the angular gradient of F -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField I₄ M} {A : Marking M}
  {S : Set M} {d ε : ℝ} {p : M}


namespace Grid
variable {P : Grid M} {z Z t s n : ℝ}

namespace Strip
variable (H : Strip P g D T A S d ε z Z p)

include H

private theorem derivative_small {f : ℝ → ℝ} {b x : ℝ} (hb : b ∈ Icc (1/2:ℝ) 2)
    (hf : HasDerivAt f (b*x) 0) (he : error f 0 (z^2) ≤ ε/16*z^2)
    (h₀ : |f 0| ≤ 8*ε*z^4) (h₁ : |f (z^2)| ≤ 8*ε*z^4) : |x| ≤ ε/2 := by
  unfold error at he
  rw [zero_add,hf.deriv] at he
  have ep := H.band.pos
  have zp := H.pos
  have h : z^2 ≤ ε := (pow_le_pow_left₀ zp.le H.narrow 2).trans
    (by nlinarith only [H.band.at_most,ep])
  have ha : |b*x| ≤ ε/4 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos zp)
    rw [← abs_of_nonneg (sq_nonneg z),← abs_mul,abs_of_nonneg (sq_nonneg z),abs_le]
    have hs := mul_le_mul_of_nonneg_left (show 10^8 * z^2 ≤ 1 by
      linarith only [h,H.band.size]) (show 0 ≤ ε*z^2 by positivity)
    constructor <;> linarith only [abs_le.mp he,hs,abs_le.mp h₀,abs_le.mp h₁,
      show 0 ≤ ε*z^2 by positivity]
  rw [abs_mul,abs_of_nonneg (by linarith [hb.1] : 0 ≤ b)] at ha
  linarith only [ha,mul_le_mul_of_nonneg_right hb.1 (abs_nonneg x)]

private theorem at_end (hs : s ∈ Icc 0 (z^2)) (hn : n ∈ Icc 0 (z^2)) :
    |A.F (P.point (Z^4-z^4) s n)| ≤ 8*ε*z^4 := by
  obtain ⟨hp,hq,_⟩ := H.box.grid _ (right_mem_Icc.mpr H.nonneg) _ (short hs) _ hn
  simpa only [hq, sub_sub_cancel] using H.band.sharp_F hp

/-- No a priori estimate for either angular derivative enters here. -/
theorem gradient : ∃ B : Frame g D A.r p, Calibrated g D T A ε p B ∧
    B.val.f^2 + B.val.g^2 ≤ ε^2 := by
  let t := Z^4-z^4
  have l := left_mem_Icc.mpr (sq_nonneg z)
  have r := right_mem_Icc.mpr (sq_nonneg z)
  obtain ⟨_,_,hb,hm,_,B,R⟩ := H.box.grid _ (right_mem_Icc.mpr H.nonneg) _ (short l) _ l
  have d₁ : HasDerivAt (fun s => A.F (P.point t s 0)) (P.b t 0 0 * B.val.f) 0 := by
    refine R.first.along (f := A.F) ⟨R.cal.F_diff,?_⟩
    rw [map_smul,smul_eq_mul,← R.cal.F₁];rfl
  have d₂ : HasDerivAt (fun n => A.F (P.point t 0 n)) (P.m t 0 0 * B.val.g) 0 := by
    refine R.second.along (f := A.F) ⟨R.cal.F_diff,?_⟩
    rw [H.box.orthogonal,zero_smul,zero_add,map_smul,smul_eq_mul,← R.cal.F₂];rfl
  have f := H.derivative_small hb d₁ H.box.first (H.at_end l l) (H.at_end r l)
  have e := H.derivative_small hm d₂ H.box.second (H.at_end l l) (H.at_end l r)
  rw [← H.box.corner]
  refine ⟨B,R.cal,?_⟩
  have he := pow_le_pow_left₀ (abs_nonneg _) e 2
  have hf := pow_le_pow_left₀ (abs_nonneg _) f 2
  rw [sq_abs] at he hf
  linarith only [he,hf,sq_nonneg ε]

end Strip

end Grid

end TruthMines.Results.VacuumCharacteristicRigidity
