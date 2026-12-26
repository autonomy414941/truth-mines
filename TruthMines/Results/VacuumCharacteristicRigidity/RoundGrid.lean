module
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundCoordinates
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Transported angular boxes on a Minkowski cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
namespace Round
open ConeExample AtlasConnection
local notation "I₄" => 𝓘(ℝ, V)
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ V


def factor (Z t s n : ℝ) := (1-(Z^4-t)) / weight s n

namespace Pole
variable (a : Pole) {x : V} {Z s n t : ℝ}

def grid (x : V) (Z : ℝ) : Grid V where
  point t s n := pt (a.proj s n) (r x) ((Z^4-t)*r x)
  spin := a.spin
  b := factor Z
  k := 0
  m := factor Z

theorem in_grid (hx : x ∈ tube) (ht : Z^4-t ∈ Ioc 0 (width^4)) (s n : ℝ) :
    Polar ((a.grid x Z).point t s n) (a.proj s n) (r x) ((Z^4-t)*r x) :=
  polar (a.proj_time s n) (a.proj_len s n) (rpos hx.1) hx.2.1
    (mul_pos ht.1 (rpos hx.1)) (mul_le_mul_of_nonneg_right ht.2 (rpos hx.1).le)

theorem on_grid (hx : x ∈ tube) (ht : Z^4-t ∈ Ioc 0 (width^4)) (s n : ℝ) :
    (a.grid x Z).point t s n ∈ a.W := by
  have p := a.in_grid hx ht s n
  exact ⟨p.mem.1,by rw [p.direction,a.proj_den];exact (div_pos zero_lt_two (weight_pos s n)).ne'⟩

theorem q_grid (hx : x ∈ tube) (ht : Z^4-t ∈ Ioc 0 (width^4)) (s n : ℝ) :
    q ((a.grid x Z).point t s n) = Z^4-t :=
  (a.in_grid hx ht s n).qval.trans (mul_div_cancel_right₀ _ (rpos hx.1).ne')

theorem factor_rate (hx : x ∈ tube) (ht : Z^4-t ∈ Ioc 0 (width^4)) (s n : ℝ) :
    HasDerivAt (fun u => factor Z u s n)
      (factor Z t s n * ratio ((a.grid x Z).point t s n)) t := by
  have h := (((hasDerivAt_id' t).const_sub (Z^4)).const_sub 1).div_const (weight s n)
  rw [ratio_inv (a.in_grid hx ht s n).mem.1,a.q_grid hx ht]
  have e := sub_pos.mpr (ht.2.trans_lt wq)
  have h' := weight_pos s n
  convert h using 1
  · rfl
  unfold factor
  field_simp

private theorem time_motion (hx : x ∈ tube) (ht : Z^4-t ∈ Ioc 0 (width^4)) (s n : ℝ) :
    Moves (fun u => (a.grid x Z).point u s n) t (A.out ((a.grid x Z).point t s n)) := by
  let y := (a.grid x Z).point t s n
  have h := a.in_grid hx ht s n
  refine path_rate (a.proj s n) (hasDerivAt_const t (r x))
    (((hasDerivAt_id' t).const_sub (Z^4)).mul_const (r x)) _ ?_
  change (_ : V) = (r y • (T + outward y) : V)
  unfold y
  rw [h.rn,h.direction]
  module

private theorem first_motion (hx : x ∈ tube) (ht : Z^4-t ∈ Ioc 0 (width^4)) (s n : ℝ) :
    let y := (a.grid x Z).point t s n
    Moves (fun u => (a.grid x Z).point t u n) s (factor Z t s n • a.E 2 y) := by
  let y := (a.grid x Z).point t s n
  have h := a.in_grid hx ht s n
  refine angle_motion (b := r x) (c := (Z^4-t)*r x) (a.proj_first s n) _ ?_
  change (_ : V) = (factor Z t s n • (r y • a.turn (outward y) a.i) : V)
  unfold y
  rw [h.rn,h.direction,factor,div_eq_mul_inv]
  module

private theorem second_motion (hx : x ∈ tube) (ht : Z^4-t ∈ Ioc 0 (width^4)) (s n : ℝ) :
    let y := (a.grid x Z).point t s n
    Moves ((a.grid x Z).point t s) n (factor Z t s n • a.E 3 y) := by
  let y := (a.grid x Z).point t s n
  have h := a.in_grid hx ht s n
  refine angle_motion (b := r x) (c := (Z^4-t)*r x) (a.proj_second s n) _ ?_
  change (_ : V) = (factor Z t s n • (r y • a.turn (outward y) a.j) : V)
  unfold y
  rw [h.rn,h.direction,factor,div_eq_mul_inv]
  module

theorem adapted (hx : x ∈ tube) (ht : Z^4-t ∈ Ioc 0 (width^4)) (s n : ℝ) :
    ∃ B, (a.grid x Z).Adapted flat ∂₀ observer A small t s n B := by
  have h := a.on_grid hx ht s n
  have b := a.factor_rate hx ht s n
  have m := (a.in_grid hx ht s n).mem
  refine ⟨a.basis h,a.calibrated h sp (bound m),rfl,a.time_motion hx ht s n,
    a.first_motion hx ht s n,?_,rfl,?_,?_,?_⟩
  · change Moves _ _ ((0:ℝ) • _ + _)
    rw [zero_smul,zero_add]
    exact a.second_motion hx ht s n
  · simpa [grid,Grid.val,Spin.map,spin] using b
  · simp [grid,Grid.val,Spin.map,spin]
    exact hasDerivAt_const t (0:ℝ)
  · simpa [grid,Grid.val,Spin.map,spin] using b

end Pole

end Round

end TruthMines.Results.VacuumCharacteristicRigidity
