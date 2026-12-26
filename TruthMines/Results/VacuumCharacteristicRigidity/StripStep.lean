module
public import TruthMines.Results.VacuumCharacteristicRigidity.TorsionForce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A summable one-strip estimate for torsion -/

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

private theorem endpoint (hs : s ∈ Icc 0 (z^2)) :
    let t := Z^4-z^4
    |P.corrected t s - P.corrected 0 s -
      P.b t s 0 * ((P.val t 0 0).q - (P.val 0 0 0).q)| ≤ 450000*ε*z := by
  let t := Z^4-z^4
  have l := left_mem_Icc.mpr H.nonneg
  have r := right_mem_Icc.mpr H.nonneg
  have hn : (0:ℝ) ∈ Icc 0 (z^2) := left_mem_Icc.mpr (sq_nonneg z)
  have ep := H.band.pos
  have zp := H.pos
  have err (u : ℝ) (hu : u ∈ Icc 0 (Z^4-z^4)) :
      |P.b u s 0 * ((P.val u s 0).q - (P.val u 0 0).q)| ≤ 8*ε*z := by
    have hb := (H.box.grid _ hu _ (short hs) _ hn).2.2.1
    rw [abs_mul,abs_of_nonneg (by linarith [hb.1] : 0 ≤ P.b u s 0)]
    linarith only [mul_le_mul hb.2 (H.torsion_variation hu hs) (abs_nonneg _) zero_le_two]
  have hq : |(P.val 0 0 0).q| ≤ ε/z := by
    have h := (H.optical l (short hn) hn).2.2.2
    unfold Spin.torsionSq at h
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith only [h,H.one,sq_nonneg (P.val 0 0 0).p]
  have prod : |(P.b t s 0-P.b 0 s 0) * (P.val 0 0 0).q| ≤ 32768*ε*z := by
    rw [abs_mul]
    refine (mul_le_mul (H.change (short hs) hn).1 hq (abs_nonneg _) (by positivity)).trans ?_
    have e := (mul_le_of_le_one_left zp.le H.band.at_most).trans
      (H.narrow.trans H.band.at_most)
    field_simp
    exact e
  dsimp only [corrected]
  rw [abs_le]
  unfold t at prod
  constructor <;> linarith only [abs_le.mp prod,abs_le.mp (H.bending hs),
    abs_le.mp (err _ l),abs_le.mp (err _ r),show 0 ≤ ε*z by positivity]

private theorem edge_cost :
    (Z^4-z^4) * (2*(256*(ε/z))) +
    z^2 * ((Z^4-z^4) * (2048*(ε/z)^2)) ≤ z^2*(50000*ε*z) := by
  have ep := H.band.pos
  have zp := H.pos
  have h₁ : (Z^4-z^4) * (2*(256*(ε/z))) ≤ z^2 * (8192*ε*z) :=
    (mul_le_mul_of_nonneg_right H.duration (by positivity)).trans
      (le_of_eq (by field_simp;ring))
  have h₂ : (Z^4-z^4) * (2048*(ε/z)^2) ≤ 32768*ε*z := by
    refine (mul_le_mul_of_nonneg_right H.duration (by positivity)).trans ?_
    have e := (mul_le_of_le_one_left zp.le H.band.at_most).trans
      (H.narrow.trans H.band.at_most)
    field_simp
    linarith only [e]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg z),show 0 ≤ ε*z^3 by positivity]

variable (hD : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn V ∞ D.toFun W)
  (htor : D.torsion = 0) (hr : ∀ p, ricciTensor D hD htor p = 0)

include hD htor hr

/-- The flux term through the two lateral sides loses the inverse
angular width, still leaving a gain of a full power of z. -/
theorem step : (P.val (Z^4-z^4) 0 0).q ≤ (P.val 0 0 0).q + 2000000*ε*z := by
  by_contra! h
  have zp := H.pos
  have ep := H.band.pos
  have bound (s : ℝ) (hs : s ∈ Icc 0 (z^2)) :
      100000*ε*z ≤ P.corrected (Z^4-z^4) s - P.corrected 0 s := by
    have b := (H.box.grid _ (right_mem_Icc.mpr H.nonneg) _ (short hs)
      _ (left_mem_Icc.mpr (sq_nonneg z))).2.2.1.1
    have hq : 2000000*ε*z ≤ (P.val (Z^4-z^4) 0 0).q - (P.val 0 0 0).q := by
      linarith only [h]
    linarith only [abs_le.mp (H.endpoint hs),mul_le_mul b hq (by positivity)
      (by linarith only [b]),show 0 ≤ ε*z by positivity]
  have a := strip_balance (sq_nonneg z) H.nonneg P.corrected P.turn H.box.regular
    (fun _ ht _ hs => H.balance hD htor hr ht hs) bound
  linarith only [a,H.edge_cost,show 0 < ε*z^3 by positivity]

end Strip

end Grid

end TruthMines.Results.VacuumCharacteristicRigidity
