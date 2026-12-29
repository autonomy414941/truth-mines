module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.FundamentalSphereMoments
import all TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.Polarization

/-! # Exact ordered-pair Wick contraction of uniform SU(2) Haar

All pairing orderings are retained with their multiplicities, so the
normalization is expressed using a factorial and the existing axial
moment. No sampling, approximate matrix norm, or independent-pair
assumption enters this local contraction identity.
-/

@[expose] public section

noncomputable section
open Finset _root_.MeasureTheory
open scoped BigOperators Matrix RealInnerProductSpace
open TruthMines.Core.Probability.VonMisesFisher
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

private def pairFunctionEquiv (k : ℕ) :
    (Fin (k+k) → Fin (k+k)) ≃ (Fin k → Fin (k+k) × Fin (k+k)) where
  toFun f i := (f (Fin.castAdd k i),f (Fin.natAdd k i))
  invFun f := Fin.addCases (fun i => (f i).1) (fun i => (f i).2)
  left_inv f := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      exact Fin.addCases_left j
    · intro j
      exact Fin.addCases_right j
  right_inv f := by
    funext i
    simp only [Fin.addCases_left,Fin.addCases_right]

private theorem bilinear_power_expand (k : ℕ) (H : Fin (k+k) → Fin (k+k) → ℂ)
    (S : Finset (Fin (k+k))) :
    (∑ a ∈ S,∑ b ∈ S,H a b)^k =
      ∑ f : Fin (k+k) → Fin (k+k),if ∀ j,f j∈S then
        ∏ i : Fin k,H (f (Fin.castAdd k i)) (f (Fin.natAdd k i)) else 0 := by
  classical
  calc
    _ = ∏ _i : Fin k,∑ q ∈ S×ˢS,H q.1 q.2 := by
      simp only [sum_product,prod_const,card_univ,Fintype.card_fin]
    _ = ∑ f : Fin k → Fin (k+k) × Fin (k+k),
        if ∀ i,(f i).1 ∈ S ∧ (f i).2 ∈ S then
          ∏ i,H (f i).1 (f i).2 else 0 := by
      rw [prod_univ_sum,← sum_filter]
      congr 1
      ext f
      simp [Fintype.mem_piFinset]
    _ = _ := by
      symm
      refine Fintype.sum_equiv (pairFunctionEquiv k) _ _ ?_
      intro f
      have he : (∀ j,f j∈S) ↔
          ∀ i : Fin k,f (Fin.castAdd k i)∈S ∧ f (Fin.natAdd k i)∈S := by
        refine ⟨fun h i => ⟨h _,h _⟩,fun h j => ?_⟩
        refine Fin.addCases ?_ ?_ j
        · intro i
          exact (h i).1
        · intro i
          exact (h i).2
      simp only [pairFunctionEquiv,Equiv.coe_fn_mk,he]
      rfl

private theorem polarization_bilinear_complex (k : ℕ) (H : Fin (k+k) → Fin (k+k) → ℂ) :
    (∑ S ∈ (univ : Finset (Fin (k+k))).powerset,(-1:ℂ)^(k+k-S.card)*
      (∑ a ∈ S,∑ b ∈ S,H a b)^k) =
      ∑ σ : Equiv.Perm (Fin (k+k)),∏ i : Fin k,H (σ (Fin.castAdd k i)) (σ (Fin.natAdd k i)) := by
  classical
  simp only [bilinear_power_expand,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  calc
    _ = ∑ f : Fin (k+k) → Fin (k+k),
        (∑ S ∈ (univ : Finset (Fin (k+k))).powerset,
          if ∀ j,f j∈S then (-1:ℂ)^(k+k-S.card) else 0)*
          ∏ i : Fin k,H (f (Fin.castAdd k i)) (f (Fin.natAdd k i)) := by
      apply sum_congr rfl
      intro f _
      rw [sum_mul]
      apply sum_congr rfl
      intro S _
      split_ifs <;> simp
    _ = _ := by simp only [fiber_sign_sum,ite_mul,one_mul,zero_mul,sum_surjective_perms]

private theorem polarization_bilinear_real (k : ℕ) (H : Fin (k+k) → Fin (k+k) → ℝ) :
    (∑ S ∈ (univ : Finset (Fin (k+k))).powerset,(-1:ℝ)^(k+k-S.card)*
      (∑ a ∈ S,∑ b ∈ S,H a b)^k) =
      ∑ σ : Equiv.Perm (Fin (k+k)),∏ i : Fin k,H (σ (Fin.castAdd k i)) (σ (Fin.natAdd k i)) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  exact polarization_bilinear_complex k (fun a b => (H a b:ℂ))

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S4" => Metric.sphere (0 : E4) 1

/-- All ordered pairings of the actual direction arguments, with
the first half of a permutation paired against its second half. -/
def orderedPairMoment (k : ℕ) (v : Fin (k+k) → E4) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (k+k)),∏ i : Fin k,
    inner ℝ (v (σ (Fin.castAdd k i))) (v (σ (Fin.natAdd k i)))

theorem polarized_norm_power_eq_orderedPairMoment (k : ℕ) (v : Fin (k+k) → E4) :
    (∑ S ∈ (univ : Finset (Fin (k+k))).powerset,(-1:ℝ)^(k+k-S.card)*
      ‖∑ a ∈ S,v a‖^(k+k)) = orderedPairMoment k v := by
  have hnorm (S : Finset (Fin (k+k))) :
      ‖∑ a ∈ S,v a‖^(k+k) = (∑ a ∈ S,∑ b ∈ S,inner ℝ (v a) (v b))^k := by
    rw [pow_add,← mul_pow,← pow_two,← real_inner_self_eq_norm_sq,sum_inner]
    simp_rw [inner_sum]
  simp_rw [hnorm]
  exact polarization_bilinear_real k (fun a b => inner ℝ (v a) (v b))

/-- Exact even mixed spherical Wick moment; the ordered convention
retains all (2k)! permutations instead of silently choosing pairings. -/
theorem uniformSphere_four_wick_ordered (k : ℕ) (v : Fin (k+k) → E4) :
    ((k+k).factorial:ℝ)*(∫ x : S4,∏ j,projection 4 (v j) x ∂uniformSphere E4) =
      axialMoment 4 (k+k)*orderedPairMoment k v := by
  rw [uniformSphere_four_mixed_projection]
  calc
    _ = (∑ S ∈ (univ : Finset (Fin (k+k))).powerset,(-1:ℝ)^(k+k-S.card)*
        ‖∑ a ∈ S,v a‖^(k+k))*axialMoment 4 (k+k) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro S _
      ring
    _ = _ := by rw [polarized_norm_power_eq_orderedPairMoment,mul_comm]

/-- Exact Wick contraction of the actual relative fundamental SU(2)
traces around one Haar variable. -/
theorem sunHaar_two_relative_trace_wick_ordered (k : ℕ) (g : Fin (k+k) → SUN 2) :
    ((k+k).factorial:ℝ)*(∫ h : SUN 2,∏ j,(g j*h⁻¹).val.trace.re ∂sunHaar 2) =
      (2:ℝ)^(k+k)*axialMoment 4 (k+k)*
        orderedPairMoment k (fun j => (su2SphereCoordinate (g j)).val) := by
  let v (j : Fin (k+k)) := (su2SphereCoordinate (g j)).val
  have hm := sunHaar_two_mixed_projection (k+k) v
  have he (h : SUN 2) : (∏ j,(g j*h⁻¹).val.trace.re) =
      (2:ℝ)^(k+k)*∏ j,projection 4 (v j) (su2SphereCoordinate h) := by
    simp only [relative_fundamental_trace,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      projection,v]
  rw [show (∫ h : SUN 2,∏ j,(g j*h⁻¹).val.trace.re ∂sunHaar 2) =
       ∫ h : SUN 2,(2:ℝ)^(k+k)*∏ j,projection 4 (v j) (su2SphereCoordinate h) ∂sunHaar 2
       from integral_congr_ae (Filter.Eventually.of_forall he),integral_const_mul]
  calc
    _ = (2:ℝ)^(k+k)*(((k+k).factorial:ℝ)*
        ∫ h,∏ j,projection 4 (v j) (su2SphereCoordinate h) ∂sunHaar 2) := by ring
    _ = _ := by
      rw [hm]
      have heq : (∑ S ∈ (univ : Finset (Fin (k+k))).powerset,
          (-1:ℝ)^(k+k-S.card)*(‖∑ a ∈ S,v a‖^(k+k)*axialMoment 4 (k+k))) =
          axialMoment 4 (k+k)*orderedPairMoment k v := by
        calc
          _ = (∑ S ∈ (univ : Finset (Fin (k+k))).powerset,(-1:ℝ)^(k+k-S.card)*
              ‖∑ a ∈ S,v a‖^(k+k))*axialMoment 4 (k+k) := by
            rw [sum_mul]
            apply sum_congr rfl
            intro S _
            ring
          _ = _ := by rw [polarized_norm_power_eq_orderedPairMoment,mul_comm]
      rw [heq]
      ring

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
