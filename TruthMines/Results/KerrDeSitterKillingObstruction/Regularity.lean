module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Side
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Continuity of the real invariant and of the angular quotient,
including on the equator. No division by latitude is used. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

def meridian (z : ℝ × ℝ) : V := ![z.1,z.2,0,0]

theorem meridian_cont : Continuous meridian := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [meridian] <;> fun_prop

namespace Parameters
variable {b : Parameters} {l u : ℝ} {p : V} {ω : ℝ}

private theorem form_cont (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (hx : p 1 ∈ Ioo (-1) 1) (i j : Fin 4) :
    ContinuousAt (fun q => killingForm b ω q i j) p := by
  have d (k m : Fin 4) : ContinuousAt (fun q => partialCoord k (b.flat ω m) q) p := by
    have c : ContDiffAt ℝ 1 (b.flat ω m) p :=
      (h.smooth hr hx m 2).add (contDiffAt_const.mul (h.smooth hr hx m 3))
    exact (c.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  exact ((d i j).sub (d j i)).div_const 2

private theorem inv_cont (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (hx : p 1 ∈ Ioo (-1) 1) (i j : Fin 4) : ContinuousAt (fun q => (b.metric q)⁻¹ i j) p := by
  have openr : ∀ᶠ q : V in 𝓝 p, q 0 ∈ Ioo l u :=
    (continuous_apply 0).continuousAt.eventually (Ioo_mem_nhds hr.1 hr.2)
  have openx : ∀ᶠ q : V in 𝓝 p, q 1 ∈ Ioo (-1) 1 :=
    (continuous_apply 1).continuousAt.eventually (Ioo_mem_nhds hx.1 hx.2)
  have co := continuousAt_apply (0:Fin 4) p
  have ca := continuousAt_apply (1:Fin 4) p
  have a : ContinuousAt (fun q => b.inverse q i j) p := by
    have s := (h.sig hr (p 1)).ne'
    have d := (mul_pos (mul_pos (h.sig hr (p 1)) (h.delta hr)) (h.angular hx)).ne'
    have cy : ContinuousAt (fun q : V => b.Δ (q 0)) p := by unfold Δ A; fun_prop
    have sy : ContinuousAt (fun q : V => b.σ (q 0) (q 1)) p := by unfold σ; fun_prop
    have ay : ContinuousAt (fun q : V => b.J (q 1)) p := by unfold J; fun_prop
    have ry : ContinuousAt (fun q : V => b.A (q 0)) p := ((continuousAt_apply 0 p).pow 2).add continuousAt_const
    have w := (continuousAt_const (y := b.Ξ^2)).div ((sy.mul cy).mul ay) d
    have e := (continuousAt_const (y := (1:ℝ))).sub (ca.pow 2)
    have ka := continuousAt_const (x := p) (y := b.a)
    have ta := w.mul ((((ka.mul e).pow 2).mul cy).sub ((ry.pow 2).mul ay))
    have ma := (w.mul ka).mul ((e.mul cy).sub (ry.mul ay))
    have fa := w.mul (cy.sub ((ka.pow 2).mul ay))
    fin_cases i <;> fin_cases j <;> first
      | exact continuousAt_const
      | exact cy.div sy s
      | exact ay.div sy s
      | exact ta
      | exact ma
      | exact fa
  apply a.congr
  filter_upwards [openr,openx] with q r x
  rw [h.inv r x]

private theorem sum4 {f : Fin 4 → V → ℝ} (a : ∀ i, ContinuousAt (f i) p) :
    ContinuousAt (fun q => ∑ i, f i q) p := by
  simp only [Fin.sum_univ_four]
  exact (((a 0).add (a 1)).add (a 2)).add (a 3)

theorem square_cont (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (hx : p 1 ∈ Ioo (-1) 1) : ContinuousAt (square b ω) p := by
  let L := fun q => (b.metric q)⁻¹ * killingForm b ω q
  have a (i j : Fin 4) : ContinuousAt (fun q => L q i j) p := by
    simp only [L,Matrix.mul_apply]
    apply sum4
    exact fun k =>
      (inv_cont h hr hx i k).mul (form_cont h hr hx k j)
  change ContinuousAt (fun q => ∑ i, ∑ j, L q i j * L q j i) p
  apply sum4
  intro i
  apply sum4
  exact fun j => (a i j).mul (a j i)

theorem side_cont (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (hx : p 1 ∈ Ioo (-1) 1) : ContinuousAt (b.side ω) p := by
  have s := (mul_pos (h.sig hr (p 1)) (pow_pos h.xi 4)).ne'
  have a := form_cont (ω := ω) h hr hx 0 2
  have c := form_cont (ω := ω) h hr hx 0 3
  have e : ContinuousAt (b.flat ω 2) p :=
    (h.diff hr hx 2 2).continuousAt.add (continuousAt_const.mul (h.diff hr hx 2 3).continuousAt)
  have co := continuousAt_apply (0:Fin 4) p
  have ca := continuousAt_apply (1:Fin 4) p
  have ad : ContinuousAt (fun q : V => b.A (q 0)) p :=
    ((continuousAt_apply 0 p).pow 2).add continuousAt_const
  have qa := continuousAt_const (x := p) (y := b.a)
  have qi := continuousAt_const (x := p) (y := b.Ξ^2)
  have r : ContinuousAt (b.R ω) p := qi.mul ((ad.mul a).add (qa.mul c))
  have t : ContinuousAt (b.S ω) p :=
    qi.mul (((qa.mul (continuousAt_const.sub (ca.pow 2))).mul a).add c)
  have y : ContinuousAt (b.Y ω) p :=
    ((continuousAt_const.add (continuousAt_const.mul (ca.pow 2))).mul
      (qa.sub (continuousAt_const.mul ad))).add ((qa.mul qi).mul e)
  have d : ContinuousAt (fun q : V => b.Δ (q 0)) p := by unfold Δ A; fun_prop
  have o : ContinuousAt (fun q : V => b.σ (q 0) (q 1)) p := by unfold σ; fun_prop
  exact ((r.mul y).add ((continuousAt_const.mul d).mul t)).neg.div (o.mul continuousAt_const) s

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
