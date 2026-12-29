module
public import TruthMines.Results.MyersPerryRigidity.Separation
public import TruthMines.Results.MyersPerryRigidity.RegularWeight
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The regular multiplier on actual stationary scalar gradients. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


namespace Multiplier

open Separation
variable {m : Sym2Field5} {x : Vec5} {U : Set Vec5}

def vector (m : Sym2Field5) (u : Scalar) (x : Vec5) : Vec5 :=
  coords.symm (grad m u x)

theorem evaluate (u : Scalar) (x X : Vec5) :
    fderiv ℝ u x X = ∑ i, X i * pderiv5 i u x := by
  have he : ∑ i, X i • basisVec5 i = X := by
    ext j
    simp [basisVec5,Pi.single_apply]
  conv_lhs => rw [← he]
  simp only [pderiv5,TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong,map_sum,map_smul,smul_eq_mul]

theorem lower (h : Patch m U) (hx : x ∈ U) (u : Scalar) (i : I) :
    (∑ j, m x i j * grad m u x j) = pderiv5 i u x := by
  let a := fun j => pderiv5 j u x
  change (Matrix.mulVec (m x) (Matrix.mulVec (m x)⁻¹ a)) i = a i
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.hd x hx)),
    Matrix.one_mulVec]

theorem recover (h : Patch m U) (hx : x ∈ U) (u : Scalar) (X : Vec5) :
    bilinForm5 (m x) (vector m u x) X = fderiv ℝ u x X := by
  unfold bilinForm5
  rw [Finset.sum_comm,evaluate]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lower h hx u i,mul_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show m x j i = m x i j from congrFun (congrFun (h.hs x hx) i) j]
  rfl

theorem pair_vector (u v : Scalar) (m : Sym2Field5) (x : Vec5) :
    fderiv ℝ u x (vector m v x) = pair m v u x := by
  rw [evaluate]
  rfl

theorem square_vector (h : Patch m U) (hx : x ∈ U) (u : Scalar) :
    quadForm5 (m x) (vector m u x) = pair m u u x := by
  rw [quadForm5,recover h hx,pair_vector]

def regularForm (m : Sym2Field5) (x : Vec5) (γ β : ℝ) (X : Vec5) : ℝ :=
  -4*radialHess m x X + 2*γ*quadForm5 (m x) X + 4*β*tangentPenalty m x X

theorem regular_principal (h : Patch m U) (hx : x ∈ U) (hr : ContDiffOn ℝ ∞ radius U)
    (γ v : Scalar) (β l : ℝ) (ht : pderiv5 0 v x = 0) :
    principal m radius (Regular.sigma radius β l) (Regular.mu radius γ β l) v x =
      Regular.sigma radius β l x * regularForm m x (γ x) β (vector m v x) := by
  rw [Regular.principal_eq h hx hr]
  unfold regularForm tangentPenalty
  rw [square_vector h hx,pair_vector,pair_symm h hx v radius,recover h hx]
  have hz : fderiv ℝ v x (basisVec5 0) = 0 := ht
  rw [hz,zero_pow (by decide : 2 ≠ 0),add_zero]
  rfl

theorem normal_square (h : Patch m U) (hx : x ∈ U) :
    quadForm5 (m x) (normal m x) = pair m radius radius x :=
  square_vector h hx radius

theorem regularForm_mono (m : Sym2Field5) (x : Vec5) (γ : ℝ) {a b : ℝ}
    (hb : a ≤ b) (X : Vec5) : regularForm m x γ a X ≤ regularForm m x γ b X := by
  have ht : 0 ≤ tangentPenalty m x X := by unfold tangentPenalty; positivity
  unfold regularForm
  gcongr

theorem regularForm_scale (m : Sym2Field5) (x : Vec5) (γ β : ℝ) (t : ℝ) (X : Vec5) :
    regularForm m x γ β (t • X) = t^2 * regularForm m x γ β X := by
  exact (((hess_lines m x).add (metric_lines (m x)) (2*γ)).add
    (penalty_lines m x) (4*β)).scale t X

theorem cd_hess (h : Patch m U) {R : Scalar} (hr : ContDiffOn ℝ ∞ R U) (i j : I) :
    ContDiffOn ℝ ∞ (fun y => Hess m R y i j) U :=
  (cd_deriv h (cd_deriv h hr j) i).sub (ContDiffOn.sum fun k _ =>
    (contDiffOn_christoffel5 h.ho h.hg h.hd k i j).mul (cd_deriv h hr k))

private theorem cont_sum (s : Finset I) {f : I → Vec5 × Vec5 → ℝ} {p : Vec5 × Vec5}
    (hf : ∀ i ∈ s, ContinuousAt (f i) p) :
    ContinuousAt (fun z => ∑ i ∈ s, f i z) p := by
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hf _ (Finset.mem_insert_of_mem hj)))

theorem continuous_form (h : Patch m U) (hr : ContDiffOn ℝ ∞ radius U)
    {γ : Vec5 → ℝ} (hc : Continuous γ) (β : ℝ) {p : Vec5 × Vec5} (hx : p.1 ∈ U) :
    ContinuousAt (fun z : Vec5 × Vec5 => regularForm m z.1 (γ z.1) β z.2) p := by
  have ht (i j) : ContinuousAt (fun z : Vec5 × Vec5 => Hess m radius z.1 i j) p :=
    ((cd_hess h hr i j).continuousOn.continuousAt (h.ho.mem_nhds hx)).comp
      continuous_fst.continuousAt
  have hg (i j) : ContinuousAt (fun z : Vec5 × Vec5 => m z.1 i j) p :=
    ((h.hg i j).continuousOn.continuousAt (h.ho.mem_nhds hx)).comp continuous_fst.continuousAt
  have hd : ContinuousAt (fun z : Vec5 × Vec5 => fderiv ℝ radius z.1) p :=
    ((show ContDiffOn ℝ ∞ (fderiv ℝ radius) U from hr.fderiv_of_isOpen h.ho (by simp)).continuousOn.continuousAt (h.ho.mem_nhds hx)).comp
      continuous_fst.continuousAt
  unfold regularForm radialHess tangentPenalty quadForm5 bilinForm5
  have hX (i : I) : ContinuousAt (fun z : Vec5 × Vec5 => z.2 i) p :=
    (proj5CLM i).continuous.continuousAt.comp continuous_snd.continuousAt
  have ht₁ := hd.clm_apply continuous_snd.continuousAt
  have hγ : ContinuousAt (fun z : Vec5 × Vec5 => γ z.1) p := (hc.comp continuous_fst).continuousAt
  exact ((continuousAt_const.mul (cont_sum Finset.univ (fun i _ =>
    cont_sum Finset.univ fun j _ => ((hX i).mul (hX j)).mul (ht i j)))).add
      ((continuousAt_const.mul hγ).mul (cont_sum Finset.univ fun i _ =>
        cont_sum Finset.univ fun j _ => ((hg i j).mul (hX i)).mul (hX j)))).add
    (continuousAt_const.mul ((ht₁.pow 2).add
      ((cont_sum Finset.univ fun i _ => cont_sum Finset.univ fun j _ =>
        ((hg i j).mul (hX i)).mul continuousAt_const).pow 2)))

end Multiplier

end TruthMines.Results.MyersPerryRigidity
