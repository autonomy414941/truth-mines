module

public import TruthMines.BiquadraticDicksonK3.Kaehler
public import TruthMines.BiquadraticDicksonK3.DoublePlane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The pullback as an exterior differential

The formula is an equality in the second exterior power of relative
Kähler differentials. Evaluation at independent coordinate derivations
certifies that both the logarithmic generator and the pullback are
nonzero.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Module

variable {K L : Type*} [Field K] [Field L]

/-- The rational double-plane form, in the indicated coordinates. -/
def volume (i : K →+* L) (x r w : L) : TwoForm i := w⁻¹ • dPair i r x

/-- Pullback of `dr ∧ dX / w` along a field embedding. -/
def pullVolume {b c : K} (i : K →+* L) (f : Plane b c →+* L) : TwoForm i :=
  volume i (f (Plane.X b c)) (f (Plane.r b c)) (f (Plane.w b c))

def logarithmic (i : K →+* L) (x y : L) : TwoForm i := (x * y)⁻¹ • dPair i x y

theorem evaluate_volume (i : K →+* L) (f : Fin 2 → Dual L (OneForm i)) (x r w : L) :
    evaluate i f (volume i x r w) =
      wedge r x (tangent i (f 0)) (tangent i (f 1)) / w := by
  rw [volume, map_smul, smul_eq_mul, evaluate_pair, wedge, div_eq_inv_mul]

theorem evaluate_logarithmic (i : K →+* L) (f : Fin 2 → Dual L (OneForm i)) (x y : L) :
    evaluate i f (logarithmic i x y) =
      logD (tangent i (f 0)) x * logD (tangent i (f 1)) y -
        logD (tangent i (f 1)) x * logD (tangent i (f 0)) y := by
  rw [logarithmic, map_smul, smul_eq_mul, evaluate_pair]
  simp only [logD, div_eq_mul_inv, mul_inv_rev]
  ring

theorem volume_ne {i : K →+* L} {x r w : L} {D E : Tangent L}
    (hd : Kills i D) (he : Kills i E) (h : wedge r x D E / w ≠ 0) :
    volume i x r w ≠ 0 := by
  obtain ⟨f, rfl⟩ := hd.realized
  obtain ⟨g, rfl⟩ := he.realized
  intro hz
  have zero := evaluate_volume i ![f, g] x r w
  rw [hz, map_zero] at zero
  exact h zero.symm

theorem Source.kaehler [CharZero L] {p : Parameters K} {i : K →+* L} {P : Source (p.map i)}
    (h : P.Regular) :
    volume i P.X P.r P.w = P.coefficient • logarithmic i P.x P.y := by
  apply twoForm_ext
  intro f
  rw [evaluate_volume, map_smul, smul_eq_mul, evaluate_logarithmic]
  exact P.pullback h ((tangent_kills i (f 0)).fixed p) ((tangent_kills i (f 1)).fixed p)

namespace Parameters

variable [CharZero K] (p : Parameters K)

def pulled : TwoForm p.const := pullVolume p.const p.projection.hom

def logs : TwoForm p.const := logarithmic p.const p.generic.x p.generic.y

theorem pulled_formula : p.pulled = p.generic.coefficient • p.logs := by
  rw [pulled, pullVolume, PlaneMap.first, PlaneMap.second, PlaneMap.root]
  exact Source.kaehler p.regular

theorem pulled_ne : p.pulled ≠ 0 := by
  obtain ⟨D, E, hd, he, _, h⟩ := p.nonzero_form
  rw [pulled, pullVolume, PlaneMap.first, PlaneMap.second, PlaneMap.root]
  exact volume_ne hd he h

theorem logs_ne : p.logs ≠ 0 := by
  intro hz
  exact p.pulled_ne (by rw [pulled_formula, hz, smul_zero])

end Parameters


end TruthMines.BiquadraticDicksonK3
