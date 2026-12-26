module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Partial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exterior derivative of the stationary dual one-form on the equator. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters

def flat (b : Parameters) (ω : ℝ) (j : Fin 4) (q : V) := b.metric q j 2 + ω*b.metric q j 3

def e (b : Parameters) (ω r : ℝ) :=
  (1-b.a*ω)*(b.Λ/3*r - b.M/r^2)/b.Ξ^2

def f (b : Parameters) (ω r : ℝ) :=
  (-b.a*(1-b.a*ω)*(b.Λ/3*r - b.M/r^2) + ω*r)/b.Ξ^2

variable {b : Parameters} {l u : ℝ} {p : V} {ω r : ℝ}

private theorem even_at_zero {g : ℝ → ℝ} {d : ℝ} (h : HasDerivAt g d 0)
    (he : ∀ t, g (-t) = g t) : d = 0 := by
  have a := (hasDerivAt_id' (0:ℝ)).neg
  have g' : HasDerivAt g d (-(0:ℝ)) := by simpa
  have n : HasDerivAt (fun t => g (-t)) (d * -1) 0 := g'.comp 0 a
  simp_rw [he] at n
  linarith [h.unique n]

private theorem transverse (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (hx : p 1 = 0) (ω : ℝ) (i j : Fin 4) (hi : i ≠ 0) :
    partialCoord i (b.flat ω j) p = 0 := by
  have m : p 1 ∈ Ioo (-1) 1 := by rw [hx]; constructor <;> norm_num
  have diff : DifferentiableAt ℝ (b.flat ω j) p :=
    (h.diff hr m j 2).add ((h.diff hr m j 3).const_mul ω)
  have d := on_axis i diff
  by_cases k : i = 1
  · subst i
    rw [hx] at d
    apply even_at_zero d
    intro t
    simp [flat,metric,J,σ,axis_other]
  have eq : (fun t => b.flat ω j (axis p i t)) = fun _ => b.flat ω j p := by
    funext t
    simp [flat,metric,axis_other p hi.symm,axis_other p (Ne.symm k)]
  rw [eq] at d
  exact d.unique (hasDerivAt_const _ _)

def energy (b : Parameters) (r : ℝ) := b.Λ/3*b.A r + 2*b.M/r

theorem radial_values (ω : ℝ) (hx : p 1 = 0) (ht : 0 < r) (h : b.Exterior l u) :
    b.flat ω 2 (axis p 0 r) = (-1+(1-b.a*ω)*b.energy r)/b.Ξ^2 ∧
    b.flat ω 3 (axis p 0 r) = (-b.a*(1-b.a*ω)*b.energy r + ω*b.A r)/b.Ξ^2 := by
  have := h.xi
  simp [flat,metric,axis_other,hx,J,sigma_zero,energy,Δ,A]
  constructor <;> field_simp <;> ring

private theorem dEnergy (b : Parameters) (hr : 0 < r) :
    HasDerivAt b.energy (2*(b.Λ/3*r-b.M/r^2)) r := by
  have a := ((hasDerivAt_id' r).pow 2).add_const (b.a^2)
  have m := (hasDerivAt_const r (2*b.M)).div (hasDerivAt_id' r) hr.ne'
  unfold energy A
  convert (a.const_mul (b.Λ/3)).add m using 1
  field_simp
  ring

private theorem radial_diff (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (hx : p 1 = 0) (ω : ℝ) :
    partialCoord 0 (b.flat ω 2) p = 2*b.e ω (p 0) ∧
    partialCoord 0 (b.flat ω 3) p = 2*b.f ω (p 0) := by
  have m : p 1 ∈ Ioo (-1) 1 := by rw [hx]; constructor <;> norm_num
  have a := h.rad (Ioo_subset_Icc_self hr)
  have d := dEnergy b a
  have z (j) := on_axis 0 (f := b.flat ω j)
    ((h.diff hr m j 2).add ((h.diff hr m j 3).const_mul ω))
  constructor
  · apply (z 2).unique
    have g := ((d.const_mul (1-b.a*ω)).const_add (-1)).div_const (b.Ξ^2)
    convert g.congr_of_eventuallyEq
      (show (fun t => b.flat ω 2 (axis p 0 t)) =ᶠ[𝓝 (p 0)] _ from
        (lt_mem_nhds a).mono fun t ht => (radial_values ω hx ht h).1) using 1
    unfold e
    ring
  · apply (z 3).unique
    have g := ((d.const_mul (-b.a*(1-b.a*ω))).add
      ((((hasDerivAt_id' (p 0)).pow 2).add_const (b.a^2)).const_mul ω)).div_const (b.Ξ^2)
    convert g.congr_of_eventuallyEq
      (show (fun t => b.flat ω 3 (axis p 0 t)) =ᶠ[𝓝 (p 0)] _ from
        (lt_mem_nhds a).mono fun t ht => (radial_values ω hx ht h).2) using 1
    unfold f
    ring

theorem Exterior.form (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (hx : p 1 = 0) (ω : ℝ) :
    killingForm b ω p =
      !![0,0,b.e ω (p 0),b.f ω (p 0);
         0,0,0,0;
         -b.e ω (p 0),0,0,0;
         -b.f ω (p 0),0,0,0] := by
  have d (i j : Fin 4) : partialCoord i (b.flat ω j) p =
      if i = 0 then ![0,0,2*b.e ω (p 0),2*b.f ω (p 0)] j else 0 := by
    split
    · subst i
      have z := radial_diff h hr hx ω
      fin_cases j
      · unfold flat; simp [partialCoord,partialAlong,metric]
      · unfold flat; simp [partialCoord,partialAlong,metric]
      · exact z.1
      · exact z.2
    · exact transverse h hr hx ω i j (by assumption)
  ext i j
  change (partialCoord i (b.flat ω j) p - partialCoord j (b.flat ω i) p) / 2 = _
  rw [d,d]
  fin_cases i <;> fin_cases j <;> simp <;> ring

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
