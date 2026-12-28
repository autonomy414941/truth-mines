module

public import TruthMines.Results.WeylBlackLens.FlatSectors
public import TruthMines.Results.WeylBlackLens.LocalTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The normalization fixed by asymptotic flatness
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace End

@[simp] theorem other_other (d : End) : d.other.other = d := by cases d <;> rfl
@[simp] theorem sign_other (d : End) : d.other.sign = -d.sign := by cases d <;> simp [other,sign]

theorem unit_product (d : End) : d.unit ⬝ᵥ d.unit = 1 := by simp [unit]
theorem axis_project (d : End) : d.axis*d.axis = d.axis := by
  simp [axis,vecMulVec_mul_vecMulVec,unit_product]

theorem to_far (d : End) (k : ℝ) :
    Tendsto (fun r => k + d.sign*r) atTop d.far := by
  cases d with
  | left =>
    simpa [far,sign] using! tendsto_atBot_add_const_left atTop k (tendsto_neg_atTop_atBot (G := ℝ))
  | right => simpa [far,sign] using! tendsto_atTop_add_const_left atTop k tendsto_id

def flatPair : Mat := !![-1,0,0;0,1,0;0,0,1]

theorem normalization :
    (1+right.axis) * flatGram * (1+left.axis)ᵀ = flatPair := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [axis,flatPair,unit,index,Pi.single_apply,flatGram,
      Matrix.mul_apply,Matrix.one_apply,vecMulVec_apply,Fin.sum_univ_succ]

end End

namespace Line
variable {c : Line} {w : Weyl} {S : Finset ℝ} {k : ℝ}

theorem flat_target (h : w.Asymptotic) (k : ℝ) (d : End) :
    w.target k d.sign atTop d.axis d.free := by
  apply Weyl.target_of_leading (h.currents k d)
  intro t
  have hn := (denominator t).ne'
  cases d <;> simp only [End.sign] <;> match_scalars <;> field_simp <;> ring

theorem Raw.outer_regular (h : c.Raw w S) (d : End) :
    ∀ᶠ z in d.far, (c.outer d).Regular w z := by
  have ho : ∀ᶠ z in d.far, z ∉ S := by
    cases d with
    | left => exact (eventually_all_finset S).mpr (fun i _ => (eventually_lt_atBot i).mono
        (fun _ hh => hh.ne)) |>.mono (fun x hh hi => hh x hi rfl)
    | right => exact (eventually_all_finset S).mpr (fun i _ => (eventually_gt_atTop i).mono
        (fun _ hh => hh.ne')) |>.mono (fun x hh hi => hh x hi rfl)
  filter_upwards [ho,h.endRod d] with z hz hj
  rw [← hj]
  exact h.rod z hz

def shear (d : End) (b : Vec) := Rod.limitX d.unit d.unit b d.sign

theorem Raw.outer_scaling (h : c.Raw w S) (k : ℝ) (d : End) :
    ∀ᶠ r in atTop, dilate d.axis r⁻¹ * (c.outer d).X (k + d.sign*r) k =
      shear d (c.atEnd k d r) ∧ c.atEnd k d r d.index = 1 := by
  obtain ⟨hn,hc⟩ := h.endFrame d
  filter_upwards [(d.to_far k).eventually (h.outer_regular d),eventually_gt_atTop 0] with r hr hu
  constructor
  · simpa only [Rod.proj,hn,hc,End.axis,shear,atEnd] using! Rod.exact_scaling hu hr.dual
  · have ht := hr.dual.2
    rw [hn] at ht
    simpa [atEnd,End.unit] using! ht

def atInfinity (c : Line) (k : ℝ) (C : Mat) (r : ℝ) :=
  shear .left (c.atEnd k .left r) * C * (shear .right (c.atEnd k .right r))ᵀ

theorem Raw.at_infinity (h : c.Raw w S)
    {u : ℝ → ℝ → Mat} (hu : ∀ᶠ r in atTop, Flow.Along (w.A k r) 0 1 (u r))
    (hi : ∀ r > 0, u r 0 = w.g (r,k))
    {C : Mat} (he : ∀ᶠ r in atTop, u r 1 =
      (c.outer .left).X (k + End.left.sign*r) k * C *
        ((c.outer .right).X (k + End.right.sign*r) k)ᵀ) :
    Tendsto (c.atInfinity k C) atTop (𝓝 End.flatPair) := by
  have hl := Weyl.terminal hu hi (eventually_gt_atTop 0) (End.axis_project .left)
    (End.axis_project .right) (End.axis_project .right) (End.axis_project .left)
    (flat_target h.flat k .left) (flat_target h.flat k .right) (h.flat.metric k)
  rw [End.normalization] at hl
  apply hl.congr'
  filter_upwards [he,h.outer_scaling k .left,h.outer_scaling k .right] with r hr hh hg
  rw [hr,atInfinity,← hh.1,← hg.1]
  simp only [transpose_mul,mul_assoc]

end Line

/-! ## What the flat pairing measures before a choice of integration constants -/

namespace Line

variable {c : Line} {w : Weyl} {S : Finset ℝ} {k : ℝ}

def sheared (C : Mat) (p q f g : ℝ) : Mat :=
  !![C 0 0 - C 2 0*p + q*(-C 0 1 + C 2 1*p), C 0 1 - C 2 1*p,
      C 0 2 + g*(-C 0 1+C 2 1*p)-C 2 2*p;
     C 1 0 - f*C 2 0 + q*(-C 1 1+f*C 2 1), C 1 1-f*C 2 1,
      -f*C 2 2 + g*(-C 1 1+f*C 2 1)+C 1 2;
     -C 2 0 + C 2 1*q, -C 2 1, g*C 2 1-C 2 2]

theorem formula (C : Mat) (u v : Vec) (hu : u 2 = 1) (hv : v 1 = 1) :
    shear .left u * C * (shear .right v)ᵀ = sheared C (u 0) (v 0) (u 1) (v 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shear,End.unit,End.index,End.sign,Rod.limitX,Pi.single_apply,hu,hv,
      vecMulVec_apply,mul_apply,Fin.sum_univ_succ,one_apply,sheared] <;> ring

structure Matches (c : Line) (k : ℝ) (C : Mat) : Prop where
  fixed : C 2 1 = 0 ∧ C 2 0 = 0 ∧ C 0 1 = 0 ∧ C 0 0 = -1 ∧ C 1 1 = 1 ∧ C 2 2 = -1
  drift : c.Drift k (-(C 0 2)) (C 1 0) (-(C 1 2))

theorem Raw.readout (h : c.Raw w S) {C : Mat}
    (ht : Tendsto (c.atInfinity k C) atTop (𝓝 End.flatPair)) : Matches c k C := by
  let p r := c.atEnd k .left r 0
  let q r := c.atEnd k .right r 0
  let f r := c.atEnd k .left r 1
  let g r := c.atEnd k .right r 2
  have hh : Tendsto (fun r => sheared C (p r) (q r) (f r) (g r)) atTop (𝓝 End.flatPair) := by
    apply ht.congr'
    filter_upwards [h.outer_scaling k .left,h.outer_scaling k .right] with r hl hr
    exact formula _ _ _ hl.2 hr.2
  have aux (i j) := elem_limit hh i j
  have hj : C 2 1 = 0 := by
    have he := aux 2 1
    simp [sheared,End.flatPair] at he
    exact he
  have hi : C 2 0 = 0 := by
    have he := aux 2 0
    simp [sheared,End.flatPair,hj] at he
    exact he
  have hb : C 0 1 = 0 := by
    have he := aux 0 1
    simp [sheared,End.flatPair,hj] at he
    exact he
  have ha : C 0 0 = -1 := by
    have he := aux 0 0
    simp [sheared,End.flatPair,hj,hi,hb] at he
    exact he
  have hv : C 1 1 = 1 := by
    have he := aux 1 1
    simp [sheared,End.flatPair,hj] at he
    exact he
  have hw : C 2 2 = -1 := by
    have he := aux 2 2
    simp [sheared,End.flatPair,hj] at he
    exact neg_eq_iff_eq_neg.mp he
  refine ⟨⟨hj,hi,hb,ha,hv,hw⟩,?_,?_,?_⟩
  · simpa [sheared,End.flatPair,hj,hb,hw] using! (aux 0 2).sub_const (C 0 2)
  · simpa [sheared,End.flatPair,hj,hi,hv] using! (aux 1 0).const_sub (C 1 0)
  · simpa [sheared,End.flatPair,hj,hv,hw,sub_eq_add_neg] using! (aux 1 2).sub_const (C 1 2)

end Line

end

end TruthMines.Results.WeylBlackLens
