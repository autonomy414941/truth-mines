module

public import TruthMines.Results.KerrDeSitterContact.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public noncomputable section
open Set Filter Topology

namespace TruthMines.Results.KerrDeSitterContact.Model

variable {k : Model} {r x : ℝ}

variable {q : Event} {p : Momentum}

@[simp] theorem jet_zero (k : Model) (q : Event) (p : Momentum) : k.jet q p 0 = q := by
  simp [jet]

theorem jet_cont (k : Model) (q : Event) (p : Momentum) : Continuous (k.jet q p) := by
  unfold jet
  fun_prop

/-- Radial two-jet at tangency. -/
theorem jet_radial (hd : k.D q.1 ≠ 0) (hj : k.J q.2.1 ≠ 0) (hp : p.1 = 0) (s : ℝ) :
    (k.jet q p s).1 = q.1 + s^2 / 2 * (k.D q.1 * deriv k.R q.1 * p.2.2^2 / 2) := by
  have e : (fun z => k.H z q.2.1 p) =
      fun z => (k.J q.2.1 * p.2.1^2 - (k.R z - k.W q.2.1^2 / k.J q.2.1) * p.2.2^2)/2 := by
    funext z
    simp only [H,B,hp,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add]
    field_simp
  have d := ((((diffR hd).hasDerivAt.sub_const (k.W q.2.1 ^ 2 / k.J q.2.1)).mul_const
    (p.2.2^2)).const_sub (k.J q.2.1 * p.2.1^2)).div_const 2
  simp only [jet,e,d.deriv,hp]
  ring

/-- On each admissible latitude, take one of the two angular signs and unit
azimuthal momentum. The following identities include the turning latitudes. -/
@[expose] def witness (k : Model) (q : Event) : Momentum :=
  (0, Real.sqrt (k.B q.1 q.2.1) / k.J q.2.1, 1)

theorem null_witness (hj : k.J q.2.1 ≠ 0) (hb : 0 ≤ k.B q.1 q.2.1) :
    k.H q.1 q.2.1 (k.witness q) = 0 := by
  simp only [H,witness,div_pow,Real.sq_sqrt hb]
  field_simp
  ring

theorem jet_latitude (hj : k.J q.2.1 ≠ 0) (hb : 0 ≤ k.B q.1 q.2.1) (s : ℝ) :
    (k.jet q (k.witness q) s).2.1 =
      q.2.1 + s * Real.sqrt (k.B q.1 q.2.1) + s^2/4 * deriv (k.B q.1) q.2.1 := by
  have hJ := (diffJ k q.2.1).hasDerivAt
  have hB := (diffB k q.1 q.2.1).hasDerivAt
  let p := k.witness q
  have d := ((((hJ.mul_const (p.2.1^2)).const_add (k.D q.1 * p.1^2)).sub
    ((hB.div hJ hj).mul_const (p.2.2^2))).div_const 2)
  have b : deriv (fun z => k.H q.1 z p) q.2.1 =
      (deriv k.J q.2.1 * p.2.1^2 - (deriv (k.B q.1) q.2.1 * k.J q.2.1 -
       k.B q.1 q.2.1 * deriv k.J q.2.1) / k.J q.2.1 ^ 2 * p.2.2^2) / 2 :=
    d.deriv
  simp only [jet,← show p = k.witness q from rfl,b]
  simp only [p,witness,div_pow,Real.sq_sqrt hb]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hb]
  ring

end TruthMines.Results.KerrDeSitterContact.Model
