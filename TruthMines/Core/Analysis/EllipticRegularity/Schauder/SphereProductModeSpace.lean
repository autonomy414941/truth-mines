/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductPowerModes
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

/-! # Finite polynomial restriction spaces on the sphere product

These subspaces consist of genuine continuous functions on the compact
sphere product, spanned by the arbitrary-direction power modes. Their
finite dimensionality follows from Mathlib's bounded-total-degree
multivariate polynomial space. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

open Set Function InnerProductSpace Submodule
open scoped NNReal ContDiff Topology RealInnerProductSpace BigOperators

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

variable {i j : ℕ} {k : ℝ}
local notation "P" => AngularAmbient i j
local notation "X" => ZonalSpace (ZonalRadialSpace i)
local notation "Y" => ZonalSpace (ZonalRadialSpace j)
local notation "S" => sphereProduct (i:=i) (j:=j) k
local notation "JX" => Unit ⊕ Fin (i+1)
local notation "JY" => Unit ⊕ Fin (j+1)
local notation "J" => JX ⊕ JY

def sphereDotX (a : X) : C(S,ℝ) :=
  ⟨fun z=>k*⟪a,z.val.fst⟫_ℝ,continuous_const.mul
    (continuous_const.inner ((WithLp.fstL 2 ℝ X Y).continuous.comp continuous_subtype_val))⟩

def sphereDotY (b : Y) : C(S,ℝ) :=
  ⟨fun z=>⟪b,z.val.snd⟫_ℝ,continuous_const.inner
    ((WithLp.sndL 2 ℝ X Y).continuous.comp continuous_subtype_val)⟩

def spherePowerMode (a : X) (b : Y) (p q : ℕ) : C(S,ℝ) :=
  sphereDotX (j:=j) (k:=k) a^p*sphereDotY b^q

theorem spherePowerMode_apply (hk : 0<k) (a : X) (b : Y) (p q : ℕ) (z : S) :
    spherePowerMode a b p q z=roundPowerMode a b p q z.val := by
  have h := sphereProduct_norms hk z.property
  change (k*⟪a,z.val.fst⟫_ℝ)^p*⟪b,z.val.snd⟫_ℝ^q =
    (⟪a,z.val.fst⟫_ℝ/‖z.val.fst‖)^p*(⟪b,z.val.snd⟫_ℝ/‖z.val.snd‖)^q
  rw [h.1,h.2,div_one,div_inv_eq_mul,mul_comm k]

def spherePowerSpace (N : ℕ) : Submodule ℝ C(S,ℝ) :=
  span ℝ {u | ∃ (a : X) (b : Y) (p q : ℕ),‖a‖=1 ∧ ‖b‖=1 ∧ p+q≤N ∧
    u=spherePowerMode a b p q}

theorem spherePowerMode_mem (a : X) (b : Y) (ha : ‖a‖=1) (hb : ‖b‖=1)
    {p q N : ℕ} (h : p+q≤N) :
    spherePowerMode (k:=k) a b p q∈spherePowerSpace (i:=i) (j:=j) (k:=k) N :=
  subset_span ⟨a,b,p,q,ha,hb,h,rfl⟩

/-- Native polynomial evaluation in the algebra of actual continuous
sphere functions. -/
private def powerEval : MvPolynomial J ℝ→ₐ[ℝ] C(S,ℝ) :=
  MvPolynomial.aeval (Sum.elim (fun s=>sphereDotX (j:=j) (k:=k) (zonalBasis i s))
    (fun s=>sphereDotY (i:=i) (k:=k) (zonalBasis j s)))

private def linearPolynomialX (a : X) : MvPolynomial J ℝ :=
  ∑ s : JX,MvPolynomial.C ((zonalBasis i).repr a s)*MvPolynomial.X (Sum.inl s)

private def linearPolynomialY (b : Y) : MvPolynomial J ℝ :=
  ∑ s : JY,MvPolynomial.C ((zonalBasis j).repr b s)*MvPolynomial.X (Sum.inr s)

private theorem linearPolynomialX_degree (a : X) :
    (linearPolynomialX (j:=j) a).totalDegree≤1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X,zero_add])

private theorem linearPolynomialY_degree (b : Y) :
    (linearPolynomialY (i:=i) b).totalDegree≤1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X,zero_add])

private theorem linearPolynomialX_eval (a : X) :
    powerEval (i:=i) (j:=j) (k:=k) (linearPolynomialX a)=sphereDotX a := by
  ext z
  change ContinuousMap.evalAlgHom ℝ ℝ z (powerEval (linearPolynomialX a))=_
  simp only [linearPolynomialX,map_sum,map_mul,powerEval,MvPolynomial.aeval_C,
    MvPolynomial.aeval_X,Sum.elim_inl,AlgHom.commutes]
  change ∑ s : JX,(zonalBasis i).repr a s*(k*⟪zonalBasis i s,z.val.fst⟫_ℝ)=
    k*⟪a,z.val.fst⟫_ℝ
  calc
    _ = k*∑ s : JX,(zonalBasis i).repr a s*⟪zonalBasis i s,z.val.fst⟫_ℝ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _=>by ring
    _ = _ := by simp only [← real_inner_smul_left,← sum_inner,(zonalBasis i).sum_repr]

private theorem linearPolynomialY_eval (b : Y) :
    powerEval (i:=i) (j:=j) (k:=k) (linearPolynomialY b)=sphereDotY b := by
  ext z
  change ContinuousMap.evalAlgHom ℝ ℝ z (powerEval (linearPolynomialY b))=_
  simp only [linearPolynomialY,map_sum,map_mul,powerEval,MvPolynomial.aeval_C,
    MvPolynomial.aeval_X,Sum.elim_inr,AlgHom.commutes]
  change ∑ s : JY,(zonalBasis j).repr b s*⟪zonalBasis j s,z.val.snd⟫_ℝ=⟪b,z.val.snd⟫_ℝ
  simp only [← real_inner_smul_left,← sum_inner,(zonalBasis j).sum_repr]

/-- The power modes of bounded degree form a genuine finite-dimensional
space. No independence of their spanning family is assumed. -/
instance spherePowerSpace_finite (N : ℕ) :
    FiniteDimensional ℝ (spherePowerSpace (i:=i) (j:=j) (k:=k) N) := by
  let Q := (MvPolynomial.restrictTotalDegree J ℝ N).map
    (powerEval (i:=i) (j:=j) (k:=k)).toLinearMap
  have hsub : spherePowerSpace (i:=i) (j:=j) (k:=k) N≤Q := by
    apply span_le.mpr
    rintro u ⟨a,b,p,q,ha,hb,h,rfl⟩
    let f := linearPolynomialX (j:=j) a^p*linearPolynomialY (i:=i) b^q
    refine ⟨f,?_,?_⟩
    · apply (MvPolynomial.mem_restrictTotalDegree _ _ _).2
      calc
        _ ≤ (linearPolynomialX (j:=j) a^p).totalDegree+
          (linearPolynomialY (i:=i) b^q).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ p*(linearPolynomialX (j:=j) a).totalDegree+
          q*(linearPolynomialY (i:=i) b).totalDegree :=
            add_le_add (MvPolynomial.totalDegree_pow _ _) (MvPolynomial.totalDegree_pow _ _)
        _ ≤ p+q := by
          simpa only [mul_one] using add_le_add
            (Nat.mul_le_mul_left p (linearPolynomialX_degree (j:=j) a))
            (Nat.mul_le_mul_left q (linearPolynomialY_degree (i:=i) b))
        _ ≤ N := h
    · change powerEval f=_
      simp only [f,map_mul,map_pow,linearPolynomialX_eval,linearPolynomialY_eval,spherePowerMode]
  let : FiniteDimensional ℝ Q := inferInstance
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

/-- Powers of arbitrary (including zero) directions belong to the
unit-direction span by normalization. -/
theorem spherePowerMode_mem_general (a : X) (b : Y) {p q N : ℕ} (h : p+q≤N) :
    spherePowerMode (k:=k) a b p q∈spherePowerSpace (i:=i) (j:=j) (k:=k) N := by
  let a' : X := if a=0 then axisUnit else ‖a‖⁻¹ • a
  let b' : Y := if b=0 then axisUnit else ‖b‖⁻¹ • b
  have ha' : ‖a'‖=1 := by
    by_cases ha : a=0
    · simp [a',ha]
    · simp [a',ha,norm_smul]
  have hb' : ‖b'‖=1 := by
    by_cases hb : b=0
    · simp [b',hb]
    · simp [b',hb,norm_smul]
  have ha : a=‖a‖ • a' := by
    by_cases ha : a=0
    · simp [a',ha]
    · dsimp only [a']; rw [ite_eq_right ha,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha),one_smul]
  have hb : b=‖b‖ • b' := by
    by_cases hb : b=0
    · simp [b',hb]
    · dsimp only [b']; rw [ite_eq_right hb,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb),one_smul]
  have he : spherePowerMode (k:=k) a b p q =
      (‖a‖^p*‖b‖^q) • spherePowerMode a' b' p q := by
    ext z
    change (k*⟪a,z.val.fst⟫_ℝ)^p*⟪b,z.val.snd⟫_ℝ^q =
      (‖a‖^p*‖b‖^q)*((k*⟪a',z.val.fst⟫_ℝ)^p*⟪b',z.val.snd⟫_ℝ^q)
    conv_lhs => rw [ha,hb]
    rw [real_inner_smul_left,real_inner_smul_left,show k*(‖a‖*⟪a',z.val.fst⟫_ℝ)=
      ‖a‖*(k*⟪a',z.val.fst⟫_ℝ) by ring,mul_pow,mul_pow]
    ring
  rw [he]
  exact smul_mem _ _ (spherePowerMode_mem a' b' ha' hb' h)

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
