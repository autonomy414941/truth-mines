/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundaryHessian
import TruthMines.Core.Geometry.Lorentzian.Hypersurface.ConstraintTrace
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The actual oriented unit rotation of the horizon

Restrict the ambient nowhere zero alternating form along the genuine
lapse normal and tangent differential. Raise its first index using the
actual induced metric, and normalize the positive square scale. This
gives the global orientation-selected skew isometry squaring to minus
the identity, with no choice of global tangent frame.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Euc2" => StaticBoundaryEuc
local notation "I2" => StaticBoundaryModel
local notation "H" => StaticBoundary M

def staticBoundaryOrientation (S : CompactOrientedStaticDeSitterTriple M) (p : H) :
    TangentSpace I2 p →L[ℝ] TangentSpace I2 p →L[ℝ] ℝ :=
  (S.volForm p.1 (riemannianGrad S.g S.V p.1)).bilinearComp
    (staticBoundaryDifferential p) (staticBoundaryDifferential p)

theorem staticBoundaryOrientation_pair (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (u v : TangentSpace I2 p) :
    staticBoundaryOrientation S p u v =
      S.volForm p.1 (riemannianGrad S.g S.V p.1)
        (staticBoundaryDifferential p u) (staticBoundaryDifferential p v) := rfl

private theorem staticVol_swap12 (S : CompactOrientedStaticDeSitterTriple M)
    (p : M) (u v w : TangentSpace I3 p) :
    S.volForm p u v w = -S.volForm p v u w := by
  have h := S.volForm_alt₁₂ p (u+v) w
  simp only [map_add,add_apply,S.volForm_alt₁₂,zero_add,add_zero] at h
  linarith

private theorem staticVol_swap23 (S : CompactOrientedStaticDeSitterTriple M)
    (p : M) (u v w : TangentSpace I3 p) :
    S.volForm p u v w = -S.volForm p u w v := by
  have h := S.volForm_alt₂₃ p u (v+w)
  simp only [map_add,add_apply,S.volForm_alt₂₃,zero_add,add_zero] at h
  linarith

private theorem staticVol_alt13 (S : CompactOrientedStaticDeSitterTriple M)
    (p : M) (u v : TangentSpace I3 p) : S.volForm p u v u=0 := by
  rw [staticVol_swap12 S p u v u,S.volForm_alt₂₃,neg_zero]

theorem staticBoundaryOrientation_alternating (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (u : TangentSpace I2 p) : staticBoundaryOrientation S p u u=0 :=
  S.volForm_alt₂₃ p.1 _ _

theorem staticBoundaryOrientation_skew (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (u v : TangentSpace I2 p) :
    staticBoundaryOrientation S p u v = -staticBoundaryOrientation S p v u :=
  staticVol_swap23 S p.1 _ _ _

/-- The contraction on the real tangent plane is nonzero in every
basis, since the true lapse normal completes the two tangent columns
to a spanning family of the actual ambient tangent space. -/
theorem staticBoundaryOrientation_basis_nonzero (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (b : Module.Basis (Fin 2) ℝ (TangentSpace I2 p)) :
    staticBoundaryOrientation S p (b 0) (b 1) ≠ 0 := by
  let N := riemannianGrad S.g S.V p.1
  let L := staticBoundaryDifferential p
  let e : Fin 3 → TangentSpace I3 p.1 := ![N,L (b 0),L (b 1)]
  have hN : N≠0 := S.gradV_nonvanishing_boundary p.1 p.2
  have hNN : 0<S.g.form p.1 N N := S.riemannian p.1 N hN
  have hs (w : TangentSpace I3 p.1) : ∃ a : Fin 3→ℝ, ∑ i,a i • e i=w := by
    let t := S.g.form p.1 N w / S.g.form p.1 N N
    have hz : S.g.form p.1 N (w-t • N)=0 := by
      simp only [map_sub,map_smul,smul_eq_mul]
      dsimp [t]
      field_simp [hNN.ne']
      ring
    obtain ⟨v,hv⟩ := (staticBoundaryDifferential_range_normal S p (w-t • N)).2 hz
    have he := congrArg L (b.sum_repr v)
    simp only [Fin.sum_univ_two,map_add,map_smul] at he
    change (b.repr v 0 • L (b 0)+b.repr v 1 • L (b 1))=L v at he
    rw [show L v=w-t • N from hv] at he
    refine ⟨![t,b.repr v 0,b.repr v 1],?_⟩
    simp only [Fin.sum_univ_three,e,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two]
    calc
      _ = t • N + (b.repr v 0 • L (b 0) + b.repr v 1 • L (b 1)) := by abel
      _ = w := by rw [he]; abel
  intro h
  have h012 : S.volForm p.1 (e 0) (e 1) (e 2)=0 := h
  have h021 : S.volForm p.1 (e 0) (e 2) (e 1)=0 := by rw [staticVol_swap23 S p.1 (e 0) (e 2) (e 1),h012,neg_zero]
  have h102 : S.volForm p.1 (e 1) (e 0) (e 2)=0 := by rw [staticVol_swap12 S p.1 (e 1) (e 0) (e 2),h012,neg_zero]
  have h201 : S.volForm p.1 (e 2) (e 0) (e 1)=0 := by rw [staticVol_swap12 S p.1 (e 2) (e 0) (e 1),h021,neg_zero]
  have h120 : S.volForm p.1 (e 1) (e 2) (e 0)=0 := by rw [staticVol_swap23 S p.1 (e 1) (e 2) (e 0),h102,neg_zero]
  have h210 : S.volForm p.1 (e 2) (e 1) (e 0)=0 := by rw [staticVol_swap23 S p.1 (e 2) (e 1) (e 0),h201,neg_zero]
  have hall (i j k : Fin 3) : S.volForm p.1 (e i) (e j) (e k)=0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | apply S.volForm_alt₁₂ | apply S.volForm_alt₂₃ | apply staticVol_alt13 |
        exact h012 | exact h021 | exact h102 | exact h201 | exact h120 | exact h210
  apply S.volForm_nonvanishing p.1
  ext w x y
  obtain ⟨a,ha⟩ := hs w
  obtain ⟨b,hb⟩ := hs x
  obtain ⟨c,hc⟩ := hs y
  rw [← ha,← hb,← hc]
  simp [Fin.sum_univ_three,hall]

/-- Raise the actual restricted two-form using the true inverse metric. -/
def staticBoundarySkew (S : CompactOrientedStaticDeSitterTriple M) (p : H) :
    TangentSpace I2 p →ₗ[ℝ] TangentSpace I2 p where
  toFun u := ((staticBoundaryMetric S).musical p).symm (staticBoundaryOrientation S p u).toLinearMap
  map_add' u v := by simp
  map_smul' r u := by simp

theorem staticBoundarySkew_pair (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (u v : TangentSpace I2 p) :
    (staticBoundaryMetric S).form p (staticBoundarySkew S p u) v =
      staticBoundaryOrientation S p u v :=
  congrArg (fun L : Module.Dual ℝ (TangentSpace I2 p) => L v)
    (((staticBoundaryMetric S).musical p).apply_symm_apply (staticBoundaryOrientation S p u).toLinearMap)

theorem staticBoundarySkew_antisymmetric (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (u v : TangentSpace I2 p) :
    (staticBoundaryMetric S).form p (staticBoundarySkew S p u) v =
      -(staticBoundaryMetric S).form p u (staticBoundarySkew S p v) := by
  rw [staticBoundarySkew_pair,(staticBoundaryMetric S).symmetric p u,
    staticBoundarySkew_pair,staticBoundaryOrientation_skew]

theorem staticBoundary_exists_orthonormalBasis (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) : ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace I2 p),
      ∀ i j,(staticBoundaryMetric S).form p (b i) (b j)=if i=j then 1 else 0 := by
  have h := (staticBoundaryMetric S).exists_orthonormalBasis_of_positive (staticBoundaryMetric_positive S) p
  change ∃ b : Module.Basis (Fin (Module.finrank ℝ Euc2)) ℝ (TangentSpace I2 p),
    ∀ i j,(staticBoundaryMetric S).form p (b i) (b j)=if i=j then 1 else 0 at h
  have hd : Module.finrank ℝ Euc2=2 := by simp [StaticBoundaryEuc]
  obtain ⟨b,hb⟩ := h
  let e := finCongr hd
  refine ⟨b.reindex e,?_⟩
  intro i j
  rw [Module.Basis.reindex_apply,Module.Basis.reindex_apply,hb]
  simp

/-- The actual positive square scale is invariantly defined by trace. -/
def staticBoundaryRotationScaleSq (S : CompactOrientedStaticDeSitterTriple M) (p : H) : ℝ :=
  -LinearMap.trace ℝ (TangentSpace I2 p) (staticBoundarySkew S p * staticBoundarySkew S p)/2

private theorem staticBoundarySkew_basis (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (b : Module.Basis (Fin 2) ℝ (TangentSpace I2 p))
    (hb : ∀ i j,(staticBoundaryMetric S).form p (b i) (b j)=if i=j then 1 else 0) :
    let a := staticBoundaryOrientation S p (b 0) (b 1)
    staticBoundarySkew S p (b 0)=a • b 1 ∧ staticBoundarySkew S p (b 1)=(-a) • b 0 := by
  let g := staticBoundaryMetric S
  let a := staticBoundaryOrientation S p (b 0) (b 1)
  have h01 : g.form p (b 0) (b 1)=0 := by simp [g,hb]
  have h10 : g.form p (b 1) (b 0)=0 := by simp [g,hb]
  have h00 : g.form p (b 0) (b 0)=1 := by simp [g,hb]
  have h11 : g.form p (b 1) (b 1)=1 := by simp [g,hb]
  constructor
  · apply g.eq_of_form_eq
    intro v
    rw [staticBoundarySkew_pair,← b.sum_repr v]
    simp only [Fin.sum_univ_two,map_add,map_smul,smul_apply,smul_eq_mul,
      staticBoundaryOrientation_alternating,h10,h11,mul_one,mul_zero,zero_add]
  · apply g.eq_of_form_eq
    intro v
    rw [staticBoundarySkew_pair,← b.sum_repr v]
    simp only [Fin.sum_univ_two,map_add,map_smul,smul_apply,smul_eq_mul,
      staticBoundaryOrientation_alternating,h00,h01,mul_one,mul_zero,add_zero]
    rw [staticBoundaryOrientation_skew S p (b 1) (b 0)]

theorem staticBoundaryRotationScaleSq_positive_square (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) :
    0 < staticBoundaryRotationScaleSq S p ∧
      staticBoundarySkew S p * staticBoundarySkew S p =
        (-staticBoundaryRotationScaleSq S p) • LinearMap.id := by
  obtain ⟨b,hb⟩ := staticBoundary_exists_orthonormalBasis S p
  let a := staticBoundaryOrientation S p (b 0) (b 1)
  obtain ⟨h0,h1⟩ := staticBoundarySkew_basis S p b hb
  change staticBoundarySkew S p (b 0)=a • b 1 at h0
  change staticBoundarySkew S p (b 1)=(-a) • b 0 at h1
  have hn : a≠0 := staticBoundaryOrientation_basis_nonzero S p b
  have hsq : staticBoundarySkew S p * staticBoundarySkew S p =
      (-a^2) • LinearMap.id := by
    apply b.ext
    intro i
    fin_cases i
    · change staticBoundarySkew S p (staticBoundarySkew S p (b 0)) = (-a^2) • b 0
      rw [h0,map_smul,h1,smul_smul]
      congr 1
      ring
    · change staticBoundarySkew S p (staticBoundarySkew S p (b 1)) = (-a^2) • b 1
      rw [h1,map_smul,h0,smul_smul]
      congr 1
      ring
  have ht : staticBoundaryRotationScaleSq S p=a^2 := by
    unfold staticBoundaryRotationScaleSq
    rw [hsq,map_smul,LinearMap.trace_id]
    have hd : Module.finrank ℝ (TangentSpace I2 p)=2 := by
      change Module.finrank ℝ Euc2=2
      simp [StaticBoundaryEuc]
    rw [hd]
    simp
  rw [ht]
  exact ⟨sq_pos_of_ne_zero hn,hsq⟩

/-- The genuine global quarter-turn of the oriented boundary. -/
def staticBoundaryRotation (S : CompactOrientedStaticDeSitterTriple M) (p : H) :
    TangentSpace I2 p →ₗ[ℝ] TangentSpace I2 p :=
  (Real.sqrt (staticBoundaryRotationScaleSq S p))⁻¹ • staticBoundarySkew S p

theorem staticBoundaryRotation_antisymmetric (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (u v : TangentSpace I2 p) :
    (staticBoundaryMetric S).form p (staticBoundaryRotation S p u) v =
      -(staticBoundaryMetric S).form p u (staticBoundaryRotation S p v) := by
  simp only [staticBoundaryRotation,LinearMap.smul_apply,map_smul,smul_apply,smul_eq_mul,
    staticBoundarySkew_antisymmetric S p u v]
  ring

theorem staticBoundaryRotation_square (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (v : TangentSpace I2 p) :
    staticBoundaryRotation S p (staticBoundaryRotation S p v) = -v := by
  obtain ⟨hpos,hsq⟩ := staticBoundaryRotationScaleSq_positive_square S p
  have h := congrArg (fun L : TangentSpace I2 p →ₗ[ℝ] TangentSpace I2 p => L v) hsq
  change staticBoundarySkew S p (staticBoundarySkew S p v) =
    (-staticBoundaryRotationScaleSq S p) • v at h
  unfold staticBoundaryRotation
  simp only [LinearMap.smul_apply,map_smul,h,smul_smul]
  have hn : Real.sqrt (staticBoundaryRotationScaleSq S p)≠0 := (Real.sqrt_pos.2 hpos).ne'
  have ht := Real.sq_sqrt hpos.le
  rw [← neg_one_smul ℝ v]
  congr 1
  field_simp [hn]
  nlinarith only [ht]

theorem staticBoundaryRotation_isometry (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (v w : TangentSpace I2 p) :
    (staticBoundaryMetric S).form p (staticBoundaryRotation S p v) (staticBoundaryRotation S p w) =
      (staticBoundaryMetric S).form p v w := by
  rw [staticBoundaryRotation_antisymmetric,staticBoundaryRotation_square,map_neg,neg_neg]

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
