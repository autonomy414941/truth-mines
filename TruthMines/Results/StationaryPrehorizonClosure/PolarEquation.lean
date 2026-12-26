module

public import TruthMines.Results.StationaryPrehorizonClosure.LogCylinder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # The conjugated equation on the circle

The matrix m − i sin θ multiplies the entire residual. In particular
there are no angular derivative errors to absorb.
-/

namespace Disk
open Real

theorem transform (L : Plane →L[ℝ] DataSpace)
    (r α β c v S H s d m n : ℝ)
    (hm : α * c - β * v = m) (hn : α * v + β * c = n)
    (hs : S * m + H * n = m * s + v * d) (hd : H * c - S * v = m * d - v * s) :
    α • L (r • (c, S*c + H*v)) + β • L (r • (-v, S*(-v) + H*c)) +
      rot (L (r • (-v, S*(-v) + H*c))) =
      r • (m • (L ex + s • L ey + d • rot (L ey)) -
        v • rot (L ex + s • L ey + d • rot (L ey))) := by
  have hL (x y : ℝ) : L (x,y) = x • L ex + y • L ey := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp [ex, ey]
  calc
    _ = r • ((α*c - β*v) • L ex +
          (S * (α*c - β*v) + H * (α*v + β*c)) • L ey +
          (-v) • rot (L ex) + (H*c - S*v) • rot (L ey)) := by
        simp only [map_smul]
        rw [hL c, hL (-v)]
        simp only [map_add, map_smul]
        module
    _ = _ := by
        rw [hm, hn, hs, hd]
        simp only [map_add, map_smul, rot_rot]
        module

namespace Smooth
variable {D : Disk} (h : D.Smooth)
include h

theorem logPolar_x {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Domain → E}
    (hf : ContDiff ℝ ∞ f) (x : Base) (t θ : ℝ) :
    along ex (D.logPolar f x) (t,θ) =
      along (exp t • D.direction x θ) (slice f x) (exp t • D.direction x θ) := by
  have he := (has_x (h.smooth_logPolar hf x) t θ)
  have hp := (Real.hasDerivAt_exp t).smul_const (D.direction x θ)
  exact he.unique (((smooth_slice hf x).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hp)

theorem logPolar_y {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Domain → E}
    (hf : ContDiff ℝ ∞ f) (x : Base) (t θ : ℝ) :
    along ey (D.logPolar f x) (t,θ) =
      along (exp t • D.turn x θ) (slice f x) (exp t • D.direction x θ) := by
  have he := (has_y (h.smooth_logPolar hf x) t θ)
  have hp := (D.turn_deriv x θ).const_smul (exp t)
  exact he.unique (((smooth_slice hf x).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hp)

theorem transformed (x : Base) (t θ : ℝ) :
    (D.cylinder x).a t θ • (D.cylinder x).ut t θ +
        (D.cylinder x).b t θ • (D.cylinder x).uθ t θ +
        rot ((D.cylinder x).uθ t θ) =
      exp t • (D.m x (exp t) θ • D.first (D.polar x (exp t) θ) -
        sn θ • rot (D.first (D.polar x (exp t) θ))) := by
  let r := exp t
  let L := fderiv ℝ (slice D.u x) (r • D.direction x θ)
  let y := D.polar x r θ
  have hm : D.m x r θ * D.d y =
      cyc θ * D.d (x,0) + sn θ * (D.s y - D.s (x,0)) :=
    div_mul_cancel₀ _ (h.pos y).ne'
  have hn : D.n x r θ * D.d (x,0) =
      D.m x r θ * (D.s y - D.s (x,0)) + sn θ * D.d y :=
    div_mul_cancel₀ _ (h.pos _).ne'
  change D.a x r θ • along ex (D.logPolar D.u x) (t,θ) +
    D.b x r θ • along ey (D.logPolar D.u x) (t,θ) +
      rot (along ey (D.logPolar D.u x) (t,θ)) = _
  rw [h.logPolar_x h.u, h.logPolar_y h.u]
  refine transform L r (D.a x r θ) (D.b x r θ) (cyc θ) (sn θ) (D.s (x,0)) (D.d (x,0))
    (D.s y) (D.d y) (D.m x r θ) (D.n x r θ) ?_ ?_ ?_ ?_
  · unfold a b
    linear_combination D.m x r θ * cyc_sq θ
  · unfold a b
    linear_combination D.n x r θ * cyc_sq θ
  · linear_combination hn
  · linear_combination -hm

theorem radial_eq (x : Base) (t θ : ℝ) :
    (D.cylinder x).zt t θ + (D.cylinder x).z t θ = D.second (D.polar x (exp t) θ) := by
  change along ex (D.logPolar D.z x) (t,θ) + _ = _
  rw [h.logPolar_x h.z]
  rfl

end Smooth
end Disk
end TruthMines.Results.StationaryPrehorizonClosure
