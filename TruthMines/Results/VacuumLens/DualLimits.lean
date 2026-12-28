module

public import TruthMines.Results.VacuumLens.CornerLimits
public import TruthMines.Results.VacuumLens.AngularCofactor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reading the inverse entries in the opposite spectral coordinate
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

open Filter Topology Test

namespace Exterior

variable {e : Exterior} {j k : ℝ}

/-- Regularity of the tested numerator follows from the angular cofactor
at the first pole. No nonzero opposite residue is dropped. -/
private theorem Source.dual_regular (p : e.Source j k) (ht : e.h < e.A.tip) (P : Test) :
    DifferentiableAt ℝ (e.B.form e.h e.A P e.A.dual) (e.h-e.A.tip) := by
  let u := e.B.entry e.h e.A P e.A.dual
  have he := p.ends.left.opposite_tip p.ends.right p.length ht
  have h₁ : e.A.opp e.h e.A.dual e.A.tip = 0 := by
    simp [Chain.opp,Chain.dual,he,ht.ne']
  refine (u.derivative (s := e.B.sites) (t := e.A.sites) (x := e.h-e.A.tip)
    (h := e.h) (opposite_away p.length ht) ?_ ?_).differentiableAt
  · intro i hi hi'
    exfalso
    linarith only [ht,hi',(p.right.bounds i hi).1,p.length]
  · intro i _ hi
    rw [show i=e.A.tip by linarith]
    simp [u,Chain.entry,h₁]

private theorem reflect_derivative {h x : ℝ} {u : ℝ → ℝ} (hd : DifferentiableAt ℝ u (h-x)) :
    HasDerivAt (fun X => u (h-X)) (deriv u (h-x)*(-1)) x :=
  hd.hasDerivAt.comp x ((hasDerivAt_id' x).const_sub h)

theorem Source.inverse_mixed (p : e.Source j k) (ht : e.h < e.A.tip) :
    e.B.form e.h e.A clock e.A.dual (e.h-e.A.tip) = 0 := by
  have hd := reflect_derivative (p.dual_regular ht clock)
  have hl := ((p.ta ht).mul (p.left.angle ht)).sub ((p.left.mixed ht).mul (p.fa ht))
  simp only [mul_zero,zero_mul,sub_zero] at hl
  refine punctured_value (f := fun X => e.B.form e.h e.A clock e.A.dual (e.h-X))
    hd.differentiableAt (hl.congr' ?_)
  filter_upwards [p.near_left e.A.tip] with X hX
  exact hX.mixed.symm

theorem Source.inverse_angle (p : e.Source j k) (ht : e.h < e.A.tip) (hb : e.Balance) :
    deriv (e.B.form e.h e.A e.A.dual e.A.dual) (e.h-e.A.tip) =
      ((e.n:ℝ)^2-e.A.α^2)*e.A.r/e.A.α := by
  have hd := reflect_derivative (p.dual_regular ht e.A.dual)
  have hl := ((p.left.mixed ht).pow 2).sub ((p.left.time ht).mul (p.left.angle ht))
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hl
  have hz := punctured_value hd.differentiableAt (hl.congr' (by
    filter_upwards [p.near_left e.A.tip] with X hX
    exact hX.angle.symm))
  have hs := left_slope hd.differentiableAt hz
  rw [hd.deriv,mul_neg_one,neg_neg] at hs
  have hf := ((p.tf_slope ht).mul (p.left.mixed ht)).sub ((p.left.time ht).mul (p.ff_slope ht))
  rw [mul_zero,(p.jet ht hb).1] at hf
  have ha := e.A.α_pos
  have hr : 0 < e.A.r := p.left.positive _ (p.ends.left.tip_corner ht)
  refine (tendsto_nhds_unique hs (hf.congr' ?_)).trans ?_
  · filter_upwards [p.near_left e.A.tip] with X hX
    rw [hX.angle]
    unfold tf ff tt
    ring
  · field_simp
    ring

/-- A moving angular test may be frozen at the pole when taking
a residue. Each of the three fixed tests has at most a simple pole. -/
theorem Source.next (p : e.Source j k) (hb : e.Balance)
    {t : ℝ} (hm : t ∈ e.A.inside) (ht : ∀ i ∈ e.A.inside, i ≤ t) (hx : e.h < t) :
    e.A.own (angular (-1) (e.A.f+e.n*(e.A.tip-t))) t ^ 2 =
      e.A.α*(e.A.tip-t)^2/(e.A.δ*e.A.lapse t) := by
  have hi := (mem_erase.mp hm).2
  have hs := p.right.separated p.length hx
  have hn : Tendsto (fun X => (e.n:ℝ)*(e.A.tip-X)) (𝓝[≠] t)
      (𝓝 ((e.n:ℝ)*(e.A.tip-t))) :=
    (((tendsto_id (x := 𝓝 t)).const_sub e.A.tip).const_mul (e.n:ℝ)).mono_left
      nhdsWithin_le_nhds
  have h₁ := (e.A.entry e.h e.B e.A.rowF e.A.rowF).near_residue hi hs (corner_away p.length hx)
  have h₂ := (e.A.entry e.h e.B e.A.rowF axis).near_residue hi hs (corner_away p.length hx)
  have h₃ := (e.A.entry e.h e.B axis axis).near_residue hi hs (corner_away p.length hx)
  have hl := (h₁.add ((hn.const_mul 2).mul h₂)).add ((hn.pow 2).mul h₃)
  refine Eq.trans ?_ (tendsto_nhds_unique (hl.congr' ?_) (hb.next _ hm ht hx))
  · simp only [Chain.entry,Chain.own,Chain.rowF,axis,angular]
    ring
  · exact Eventually.of_forall fun X => by
      dsimp only
      rw [neighbour_expansion]
      unfold Exterior.ff Exterior.fa Exterior.aa Chain.form
      ring

theorem Source.spectral (p : e.Source j k) (ht : e.h < e.A.tip) (hb : e.Balance) :
    e.Spectral j k := by
  refine ⟨p.ends,?_,ht⟩
  exact ⟨punctured_value (p.time_row ht _) (p.left.time ht),
    punctured_value (p.time_row ht _) (p.left.mixed ht),p.jet ht hb,
    p.inverse_mixed ht,p.inverse_angle ht hb,fun _ hm h hx => p.next hb hm h hx⟩

end Exterior

end TruthMines.Results.VacuumLens
