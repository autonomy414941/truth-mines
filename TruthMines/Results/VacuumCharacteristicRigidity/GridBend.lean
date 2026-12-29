module
public import TruthMines.Results.VacuumCharacteristicRigidity.GridTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Estimating angular rotation by two finite differences -/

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

theorem short {x u : ℝ} (h : u ∈ Icc 0 (x^2)) : u ∈ Icc 0 (2*x^2) :=
  ⟨h.1,by linarith [h.2,sq_nonneg x]⟩

omit [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M] in
private theorem discrete (B : P.Bend ε z t s) :
    |P.k t (s+z^2) 0 - P.k t s 0 - (P.b t s (z^2) - P.b t s 0) -
      z^2 * (P.b t s 0 * P.m t s 0 * (P.val t s 0).w₂)| ≤ 2*ε*z^3 := by
  have u := B.first
  have v := B.second
  unfold error at u v
  rw [zero_add] at v
  rw [← B.identity,abs_le]
  constructor <;> linarith only [abs_le.mp u,abs_le.mp v]

include H

theorem rotating (ht : t ∈ Icc 0 (Z^4-z^4)) (hs : s ∈ Icc 0 (z^2)) :
    |(P.val t s 0).w₂| ≤ ε/z := by
  apply le_of_sq_le_sq _ (zero_le_one.trans H.one)
  rw [sq_abs]
  have h : (P.val t s 0).w₂^2 ≤ ε/z := (le_div_iff₀ H.pos).mpr (by
    rw [mul_comm];exact (H.box.bend t ht s hs).rotation)
  exact h.trans (by nlinarith only [H.one])

private theorem twist (hs : s ∈ Icc 0 (z^2)) :
    let t := Z^4-z^4
    |P.b t s 0 * P.m t s 0 * (P.val t s 0).w₂ -
      P.b 0 s 0 * P.m 0 s 0 * (P.val 0 s 0).w₂| ≤ 132000*ε*z := by
  have h₁ := discrete (H.box.bend _ (right_mem_Icc.mpr H.nonneg) s hs)
  have h₀ := discrete (H.box.bend _ (left_mem_Icc.mpr H.nonneg) s hs)
  have h : s+z^2 ∈ Icc 0 (2*z^2) :=
    ⟨add_nonneg hs.1 (sq_nonneg _),by linarith [hs.2]⟩
  have hh := short hs
  have o : (0:ℝ) ∈ Icc 0 (z^2) := left_mem_Icc.mpr (sq_nonneg z)
  obtain ⟨b,k,_⟩ := H.change hh o
  have u := (H.change hh (right_mem_Icc.mpr (sq_nonneg z))).1
  have v := (H.change h o).2.1
  dsimp only
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos H.pos)
  rw [← abs_of_nonneg (sq_nonneg z),← abs_mul,abs_of_nonneg (sq_nonneg z),abs_le]
  have ep := H.band.pos
  have zp := H.pos
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₀,abs_le.mp b,abs_le.mp k,
    abs_le.mp u,abs_le.mp v,show 0 ≤ ε*z^3 by positivity]

/-- No small spin coefficient is required. Its weighted increment
is controlled by the change in the screen coframe and the Taylor errors. -/
theorem bending (hs : s ∈ Icc 0 (z^2)) :
    let t := Z^4-z^4
    |P.b t s 0 * (P.val t s 0).w₂ - P.b 0 s 0 * (P.val 0 s 0).w₂| ≤ 400000*ε*z := by
  let t := Z^4-z^4
  have o : (0:ℝ) ∈ Icc 0 (z^2) := left_mem_Icc.mpr (sq_nonneg z)
  have l := left_mem_Icc.mpr H.nonneg
  have r := right_mem_Icc.mpr H.nonneg
  have b₀ := (H.box.grid _ l _ (short hs) 0 o).2.2.1
  have m₁ := (H.box.grid _ r _ (short hs) 0 o).2.2.2.1
  have hb : |P.b 0 s 0| ≤ 2 := abs_le.mpr ⟨by linarith [b₀.1],b₀.2⟩
  have ep := H.band.pos
  have zp := H.pos
  have h : |(P.m t s 0 - P.m 0 s 0)*P.b 0 s 0*(P.val 0 s 0).w₂| ≤ 65536*ε*z := by
    rw [abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul (H.change (short hs) o).2.2 hb (abs_nonneg _) (by positivity))
      (H.rotating l hs) (abs_nonneg _) (by positivity)).trans ?_
    have hz := H.narrow.trans H.band.at_most
    have e := (mul_le_of_le_one_left zp.le H.band.at_most).trans hz
    field_simp
    linarith only [e]
  change |P.b t s 0 * (P.val t s 0).w₂ - P.b 0 s 0 * (P.val 0 s 0).w₂| ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < P.m t s 0 by linarith only [m₁.1])
  rw [← abs_of_pos (show 0 < P.m t s 0 by linarith only [m₁.1]),← abs_mul,
    abs_of_pos (show 0 < P.m t s 0 by linarith only [m₁.1]),abs_le]
  have B := H.twist hs
  have e := mul_le_mul_of_nonneg_right m₁.1 (show 0 ≤ ε*z by positivity)
  unfold t at *
  constructor <;> linarith only [abs_le.mp B,abs_le.mp h,e,show 0 ≤ ε*z by positivity]

end Strip

end Grid

end TruthMines.Results.VacuumCharacteristicRigidity
