/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo.BalancedCornerTrace
public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo.BalancedCornerGram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Balanced triple counting for the exact local corner traces

The counting uses the six mixed-sign corners (two positive and two
negative axes). Cyclicity and reversal follow from the actual normalized
real matrix trace, so no sign-sector identification is assumed.
-/

@[expose] public noncomputable section
open scoped Matrix BigOperators
open Finset Matrix TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DStationaryGap

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo

theorem signedPlaquette_swap_directions (U : LinkField (SUN 2)) (x : SiteZ4) (a b : SignedDir) :
    signedPlaquetteSUN U x b a = (signedPlaquetteSUN U x a b)⁻¹ := by
  unfold signedPlaquetteSUN
  group

theorem signedPlaquette_same_axis (U : LinkField (SUN 2)) (x : SiteZ4) {a b : SignedDir}
    (hab : a.2=b.2) : signedPlaquetteSUN U x a b=1 := by
  have h := commMat_eq_plaquette_sub_one_mul U x a b
  rw [commMat_eq_zero_of_axis_eq U x hab] at h
  let Q := signedLinkSUN U x b * signedLinkSUN U (stepSiteZ4 x b) a
  have hQ : Q.1*(Q⁻¹).1=1 := congrArg Subtype.val (mul_inv_cancel Q)
  have hM := congrArg (fun T : EndpointMatrix => T*(Q⁻¹).1) h
  change (0:EndpointMatrix)*(Q⁻¹).1 =
    ((signedPlaquetteSUN U x a b).1-1)*Q.1*(Q⁻¹).1 at hM
  rw [Matrix.zero_mul,Matrix.mul_assoc,hQ,Matrix.mul_one] at hM
  exact Subtype.ext (sub_eq_zero.mp hM.symm)

theorem cornerTrace_cyclic (U : LinkField (SUN 2)) (x : SiteZ4) (a b c : SignedDir) :
    cornerTrace U x a b c = cornerTrace U x b c a := by
  unfold cornerTrace
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]

theorem cornerTrace_swap (U : LinkField (SUN 2)) (x : SiteZ4) (a b c : SignedDir) :
    cornerTrace U x a b c = cornerTrace U x b a c := by
  have hadj (g : SUN 2) : (g⁻¹).1=(g.1)ᴴ := by
    change (star g).1=_
    simp [Matrix.star_eq_conjTranspose]
  have h := cornerTrace_cyclic U x a b c
  unfold cornerTrace at h ⊢
  rw [signedPlaquette_swap_directions U x a b,signedPlaquette_swap_directions U x c a,
    signedPlaquette_swap_directions U x b c]
  simp only [hadj]
  have hM :
      (((signedPlaquetteSUN U x a b).1)ᴴ-1)*(((signedPlaquetteSUN U x c a).1)ᴴ-1)*
        (((signedPlaquetteSUN U x b c).1)ᴴ-1) =
      (((signedPlaquetteSUN U x b c).1-1)*((signedPlaquetteSUN U x c a).1-1)*
        ((signedPlaquetteSUN U x a b).1-1))ᴴ := by
    simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hM,Matrix.trace_conjTranspose]
  simpa [Complex.star_def] using h

theorem cornerTrace_same_axis (U : LinkField (SUN 2)) (x : SiteZ4)
    {a b c : SignedDir} (hab : a.2=b.2) : cornerTrace U x a b c=0 := by
  simp [cornerTrace,signedPlaquette_same_axis U x hab]

private theorem balancedCorners_explicit :
    balancedCorners = {![true,true,false,false],![true,false,true,false],
      ![true,false,false,true],![false,true,true,false],![false,true,false,true],
      ![false,false,true,true]} := by decide

def balancedIncreasingTripleSum (f : SignedDir → SignedDir → SignedDir → ℝ) (s : Sign4) : ℝ :=
  f (s 0,0) (s 1,1) (s 2,2)+f (s 0,0) (s 1,1) (s 3,3)+
    f (s 0,0) (s 2,2) (s 3,3)+f (s 1,1) (s 2,2) (s 3,3)

/-- The finite coefficient identity: two occurrences for each balanced
corner and each increasing triple of axes, none for monochromatic
triples. Repeated axes carry zero by the supplied genuine trace rule. -/
theorem balanced_corner_trace_count (f : SignedDir → SignedDir → SignedDir → ℝ)
    (hcyc : ∀ a b c, f a b c = f b c a) (hswap : ∀ a b c, f a b c = f b a c)
    (hzero : ∀ a b c, a.2=b.2 → f a b c=0) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      (f (true,i) (false,j) (false,k)+f (false,i) (true,j) (true,k))) =
      2*∑ s ∈ balancedCorners, balancedIncreasingTripleSum f s := by
  have hz12 (a b c : Bool) (i k : Fin 4) : f (a,i) (b,i) (c,k)=0 :=
    hzero _ _ _ rfl
  have hz23 (a b c : Bool) (i j : Fin 4) : f (a,i) (b,j) (c,j)=0 := by
    rw [hcyc]; exact hzero _ _ _ rfl
  have hz13 (a b c : Bool) (i j : Fin 4) : f (a,i) (b,j) (c,i)=0 := by
    rw [← hcyc (c,i) (a,i) (b,j)]; exact hzero _ _ _ rfl
  have hswap23 (a b c : SignedDir) : f a b c=f a c b := by
    rw [hcyc a b c,hswap b c a,hcyc c b a,hcyc b a c]
  have hswap13 (a b c : SignedDir) : f a b c=f c b a := by
    rw [hswap a b c,hswap23 b a c,hswap b c a]
  have hrevcyc (a b c : SignedDir) : f a b c=f c a b :=
    (hcyc c a b).symm
  -- The six explicit sign vectors evaluate to the six fibers over any
  -- three distinct axes. Sorting is performed only on the finite axes.
  rw [balancedCorners_explicit]
  have h₁ : (![true,true,false,false] : Sign4) ∉
      ({![true,false,true,false],![true,false,false,true],![false,true,true,false],
      ![false,true,false,true],![false,false,true,true]} : Finset Sign4) := by decide
  have h₂ : (![true,false,true,false] : Sign4) ∉
      ({![true,false,false,true],![false,true,true,false],![false,true,false,true],
      ![false,false,true,true]} : Finset Sign4) := by decide
  have h₃ : (![true,false,false,true] : Sign4) ∉
      ({![false,true,true,false],![false,true,false,true],![false,false,true,true]} : Finset Sign4) := by decide
  have h₄ : (![false,true,true,false] : Sign4) ∉
      ({![false,true,false,true],![false,false,true,true]} : Finset Sign4) := by decide
  have h₅ : (![false,true,false,true] : Sign4) ∉
      ({![false,false,true,true]} : Finset Sign4) := by decide
  rw [Finset.sum_insert h₁,Finset.sum_insert h₂,Finset.sum_insert h₃,
    Finset.sum_insert h₄,Finset.sum_insert h₅,Finset.sum_singleton]
  simp only [balancedIncreasingTripleSum,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,hz12,hz23,hz13]
  have hs021 (a b c : Bool) : f (a,0) (b,2) (c,1) = f (a,0) (c,1) (b,2) := hswap23 _ _ _
  have hs102 (a b c : Bool) : f (a,1) (b,0) (c,2) = f (b,0) (a,1) (c,2) := hswap _ _ _
  have hs120 (a b c : Bool) : f (a,1) (b,2) (c,0) = f (c,0) (a,1) (b,2) := hrevcyc _ _ _
  have hs201 (a b c : Bool) : f (a,2) (b,0) (c,1) = f (b,0) (c,1) (a,2) := hcyc _ _ _
  have hs210 (a b c : Bool) : f (a,2) (b,1) (c,0) = f (c,0) (b,1) (a,2) := hswap13 _ _ _
  have hs031 (a b c : Bool) : f (a,0) (b,3) (c,1) = f (a,0) (c,1) (b,3) := hswap23 _ _ _
  have hs103 (a b c : Bool) : f (a,1) (b,0) (c,3) = f (b,0) (a,1) (c,3) := hswap _ _ _
  have hs130 (a b c : Bool) : f (a,1) (b,3) (c,0) = f (c,0) (a,1) (b,3) := hrevcyc _ _ _
  have hs301 (a b c : Bool) : f (a,3) (b,0) (c,1) = f (b,0) (c,1) (a,3) := hcyc _ _ _
  have hs310 (a b c : Bool) : f (a,3) (b,1) (c,0) = f (c,0) (b,1) (a,3) := hswap13 _ _ _
  have hs032 (a b c : Bool) : f (a,0) (b,3) (c,2) = f (a,0) (c,2) (b,3) := hswap23 _ _ _
  have hs203 (a b c : Bool) : f (a,2) (b,0) (c,3) = f (b,0) (a,2) (c,3) := hswap _ _ _
  have hs230 (a b c : Bool) : f (a,2) (b,3) (c,0) = f (c,0) (a,2) (b,3) := hrevcyc _ _ _
  have hs302 (a b c : Bool) : f (a,3) (b,0) (c,2) = f (b,0) (c,2) (a,3) := hcyc _ _ _
  have hs320 (a b c : Bool) : f (a,3) (b,2) (c,0) = f (c,0) (b,2) (a,3) := hswap13 _ _ _
  have hs132 (a b c : Bool) : f (a,1) (b,3) (c,2) = f (a,1) (c,2) (b,3) := hswap23 _ _ _
  have hs213 (a b c : Bool) : f (a,2) (b,1) (c,3) = f (b,1) (a,2) (c,3) := hswap _ _ _
  have hs231 (a b c : Bool) : f (a,2) (b,3) (c,1) = f (c,1) (a,2) (b,3) := hrevcyc _ _ _
  have hs312 (a b c : Bool) : f (a,3) (b,1) (c,2) = f (b,1) (c,2) (a,3) := hcyc _ _ _
  have hs321 (a b c : Bool) : f (a,3) (b,2) (c,1) = f (c,1) (b,2) (a,3) := hswap13 _ _ _
  simp only [hs021,hs102,hs120,hs201,hs210,
    hs031,hs103,hs130,hs301,hs310,
    hs032,hs203,hs230,hs302,hs320,
    hs132,hs213,hs231,hs312,hs321]
  ring


/-- Summation of the true operator commutator decomposes into the two
actual mixed-sign corner traces, after reindexing the whole lattice. -/
theorem endpoint_integrated_corner_trace (U : LinkField (SUN 2)) (hfin : HasFiniteWilsonActionZ4 U)
    (i j k : Fin 4) :
    (∑' x, quatMatInner (endpointCurvature U i j x) (endpointCurvatureCommutator U i j k x)) =
      -((∑' x,cornerTrace U x (true,i) (false,j) (false,k))+
        (∑' x,cornerTrace U x (false,i) (true,j) (true,k))) := by
  have h (x : SiteZ4) :
      quatMatInner (endpointCurvature U i j x) (endpointCurvatureCommutator U i j k x) =
        quatMatInner (endpointCurvature U i j x) (endpointLeftCurvatureCommutator U i j k x) +
        quatMatInner (endpointCurvature U i j x) (endpointRightCurvatureCommutator U i j k x) := by
    rw [endpoint_curvature_commutator_split,Pi.add_apply,quatMatInner_comm]
    have he :=
      quatMatInner_linearity 1 1 (endpointLeftCurvatureCommutator U i j k x)
        (endpointRightCurvatureCommutator U i j k x) (endpointCurvature U i j x)
    simpa [quatMatInner_comm (endpointLeftCurvatureCommutator U i j k x) (endpointCurvature U i j x),
      quatMatInner_comm (endpointRightCurvatureCommutator U i j k x) (endpointCurvature U i j x)] using he
  simp_rw [h]
  have hl : Summable (fun x => quatMatInner (endpointCurvature U i j x)
      (endpointLeftCurvatureCommutator U i j k x)) := endpoint_left_corner_pairing_summable U hfin i j k
  have hr : Summable (fun x => quatMatInner (endpointCurvature U i j x)
      (endpointRightCurvatureCommutator U i j k x)) := endpoint_right_corner_pairing_summable U hfin i j k
  rw [hl.tsum_add hr]
  simp_rw [endpoint_left_corner_trace,endpoint_right_corner_trace,tsum_neg]
  have hj : (∑' x,cornerTrace U (x+endpointUnit j) (true,i) (false,j) (false,k)) =
      ∑' x,cornerTrace U x (true,i) (false,j) (false,k) := by
    simpa only [stepSiteEquiv,Equiv.coe_fn_mk,stepSiteZ4,ite_true,shiftSite_eq_add_endpointUnit] using
      (stepSiteEquiv (true,j)).tsum_eq (fun x => cornerTrace U x (true,i) (false,j) (false,k))
  have hi : (∑' x,cornerTrace U (x+endpointUnit i) (false,i) (true,j) (true,k)) =
      ∑' x,cornerTrace U x (false,i) (true,j) (true,k) := by
    simpa only [stepSiteEquiv,Equiv.coe_fn_mk,stepSiteZ4,ite_true,shiftSite_eq_add_endpointUnit] using
      (stepSiteEquiv (true,i)).tsum_eq (fun x => cornerTrace U x (false,i) (true,j) (true,k))
  rw [hj,hi]
  ring

/-- Exact balanced six-corner endpoint Weitzenböck identity. The
curvature energy uses one half of the ordered pairs and the normalized
quaternion inner product. Each increasing axis triple appears with
coefficient two at each of the six balanced corners. -/
theorem endpoint_weitzenbock_balanced (U : LinkField (SUN 2)) (hfin : HasFiniteWilsonActionZ4 U) :
    (1/2:ℝ)*(∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      ∑' x, quatMatNormSq (endpointCurvatureDerivative U i j k x)) =
      (∑ i : Fin 4, ∑' x, quatMatNormSq (endpointDivergence U i x)) +
        2*∑ s ∈ balancedCorners, balancedIncreasingTripleSum
          (fun a b c => ∑' x, cornerTrace U x a b c) s := by
  rw [endpoint_weitzenbock_energy U hfin]
  simp_rw [endpoint_integrated_corner_trace U hfin,Finset.sum_neg_distrib]
  have hcount := balanced_corner_trace_count (fun a b c => ∑' x,cornerTrace U x a b c)
    (fun a b c => tsum_congr fun x => cornerTrace_cyclic U x a b c)
    (fun a b c => tsum_congr fun x => cornerTrace_swap U x a b c)
    (fun a b c hab => by simp [cornerTrace_same_axis U _ hab])
  rw [hcount]
  ring

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
