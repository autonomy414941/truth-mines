module

public import TruthMines.Results.UntwistedSelfSimilarFillIn.Statement
public import TruthMines.Results.UntwistedSelfSimilarFillIn.MaxwellWeylAlgebra
public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.NormalFrame
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import TruthMines.Core.Geometry.Lorentzian.PolarizedMaxwellDivergence
public import TruthMines.Core.Geometry.Lorentzian.ScalarFirstJet
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ambient Four-Dimensional Homothetic Kostant Identity and Vacuum Transgression Rate

Ambient differential-geometric identities for a weight-`2` homothetic vector field `K`
(`ℒ_K g = 2 g`) in a four-dimensional pure Einstein vacuum region `W ⊆ M`:

1. **Homothetic covariant decomposition (`covDeriv_homothetic_decomp_on`,
   `homotheticBivector_eq_zero_iff_covDeriv_eq_id`)**:
   `g_p(D_u K, v) = g_p(u, v) + ω_p(u, v)` on `W` (and by density on `ι(S)`), so `ω_p = 0` iff
   `D K p = id`.
2. **Homothetic Kostant identity (`homotheticBivector_kostant_on_normal`)**:
   for normal extensions `X, Y` at `p ∈ W` (`D X p = 0`, `D Y p = 0`),
   `mvfderiv (q ↦ ω_q(X_q, Y_q)) p z = g_p(R(X_p, Y_p) z, K_p)`.
3. **4D vacuum transgression spatial divergence rate
   (`transgression_spatial_rate_eq_four_maxwellStress`)**:
   for any signed orthonormal basis `b` at `p ∈ W` (`b 0 = N`) and normal extensions `X i`
   (`X i p = b i`, `D (X i) p = 0`), the spatial trace of the ambient skew transgression pairing
   `B(u, v) = g(K, u) T[ω](K, v) - T[ω](K, u) g(K, v)` satisfies
   `∑ k : Fin 3, mvfderiv (q ↦ B_q(X_{k+1}(q), X_0(q))) p (b_{k+1}) = 4 T[ω_p](b_0, K_p)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle FiberBundle Filter Set
open scoped BigOperators ContDiff Manifold Matrix Topology

namespace TruthMines.Results.UntwistedSelfSimilarFillIn

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.TraceContraction

section AmbientHomothety

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I₀" => 𝓘(ℝ, E)
local notation "Fld" => PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M
local notation "Conn" => CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem homotheticBivector_apply (g : PseudoRiemannianMetric I₀ M) (D : Conn) (K : Fld) (p : M)
    (u v : TangentSpace I₀ p) :
    homotheticBivector g D K p u v =
      (1 / 2 : ℝ) * (g.form p (D K p u) v - g.form p (D K p v) u) := by
  simp only [homotheticBivector, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem homotheticBivector_skew (g : PseudoRiemannianMetric I₀ M) (D : Conn) (K : Fld) (p : M)
    (u v : TangentSpace I₀ p) :
    homotheticBivector g D K p u v = -homotheticBivector g D K p v u := by
  simp only [homotheticBivector_apply]
  ring

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem homotheticBivector_self (g : PseudoRiemannianMetric I₀ M) (D : Conn) (K : Fld) (p : M)
    (u : TangentSpace I₀ p) :
    homotheticBivector g D K p u u = 0 := by
  linarith [homotheticBivector_skew g D K p u u]

theorem deformation_eq_two_form_of_homothetic
    (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hc : g.Compatible D) (ht : D.torsion = 0)
    {K : Fld} {W : Set M} (hW : IsOpen W)
    (hK : IsIntrinsicHomotheticOn g K W)
    {p : M} (hp : p ∈ W) (u v : TangentSpace I₀ p) :
    g.form p (D K p u) v + g.form p (D K p v) u = 2 * g.form p u v := by
  have hK_md : MDiffAt (T% K) p :=
    ((hK.1 p hp).contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp)
  let X := extend E u
  let Y := extend E v
  have hX : MDiffAt (T% X) p := mdifferentiableAt_extend I₀ E u
  have hY : MDiffAt (T% Y) p := mdifferentiableAt_extend I₀ E v
  have hlie := (g.lieMetric_eq_deformation D hc ht K X Y p hK_md hX hY).symm.trans
    (hK.2 p hp X Y hX hY)
  simpa [PseudoRiemannianMetric.deformation, X, Y] using hlie

theorem covDeriv_homothetic_decomp_on
    (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hc : g.Compatible D) (ht : D.torsion = 0)
    {K : Fld} {W : Set M} (hW : IsOpen W)
    (hK : IsIntrinsicHomotheticOn g K W)
    {p : M} (hp : p ∈ W) (u v : TangentSpace I₀ p) :
    g.form p (D K p u) v = g.form p u v + homotheticBivector g D K p u v := by
  have hdef := deformation_eq_two_form_of_homothetic g D hc ht hW hK hp u v
  rw [homotheticBivector_apply]
  linarith

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem covDeriv_eq_id_of_decomp_and_bivector_zero
    (g : PseudoRiemannianMetric I₀ M) (D : Conn) (K : Fld) (p : M)
    (hdecomp : ∀ u v : TangentSpace I₀ p,
      g.form p (D K p u) v = g.form p u v + homotheticBivector g D K p u v)
    (hzero : homotheticBivector g D K p = 0) :
    D K p = ContinuousLinearMap.id ℝ (TangentSpace I₀ p) := by
  apply ContinuousLinearMap.ext
  intro u
  apply g.eq_of_form_eq
  intro v
  rw [hdecomp u v, hzero]
  simp

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem covAction_contMDiffAt
    (D : Conn)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (S : Fld) (hS : CMDiff[U] ∞ (T% S)) :
    ContMDiffAt I₀ ((𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun r : M => TangentSpace I₀ r →L[ℝ] TangentSpace I₀ r) q (D S q)) p :=
  ((hs U hU).contMDiff (σ := S) hS p hp).contMDiffAt (hU.mem_nhds hp)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem pair_covDeriv_contMDiffAt
    (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (K : Fld) (hK : CMDiff[U] ∞ (T% K))
    (X Y : Fld)
    (hX : ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% X) p)
    (hY : ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% Y) p) :
    ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞ (fun q => g.form q (D K q (X q)) (Y q)) p := by
  have hDK := (covAction_contMDiffAt D hs hU hp K hK).clm_bundle_apply hX
  have hpair := (g.smooth_form p).clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hDK hY
  simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
    (Bundle.contMDiffAt_totalSpace.mp hpair).2

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem homotheticBivector_field_contMDiffAt
    (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (K : Fld) (hK : CMDiff[U] ∞ (T% K))
    (X Y : Fld)
    (hX : ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% X) p)
    (hY : ContMDiffAt I₀ (𝓘(ℝ, E)).tangent ∞ (T% Y) p) :
    ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞ (fun q => homotheticBivector g D K q (X q) (Y q)) p := by
  have h1 := pair_covDeriv_contMDiffAt g D hs hU hp K hK X Y hX hY
  have h2 := pair_covDeriv_contMDiffAt g D hs hU hp K hK Y X hY hX
  have hsub : ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (g.form q (D K q (X q)) (Y q) - g.form q (D K q (Y q)) (X q))) p := by
    simpa only [Pi.smul_def, Pi.mul_def, smul_eq_mul] using
      ((contMDiffAt_const (I := I₀) (I' := 𝓘(ℝ, ℝ)) (x := p) (c := (1 / 2 : ℝ))).smul (h1.sub h2))
  exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q =>
    (homotheticBivector_apply g D K q (X q) (Y q)).symm)

/-- **Homothetic Kostant identity on point-normal extensions**: at `p ∈ W`, if `X, Y` are smooth
near `p` with `D X p = 0` and `D Y p = 0`, then
`mvfderiv (q ↦ ω_q(X_q, Y_q)) p z = g_p(R(X_p, Y_p) z, K_p)`. -/
theorem homotheticBivector_kostant_on_normal
    (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hc : g.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {K : Fld} {W : Set M} (hW : IsOpen W)
    (hK : IsIntrinsicHomotheticOn g K W)
    {p : M} (hp : p ∈ W)
    {V_nb : Set M} (hV : IsOpen V_nb) (hpV : p ∈ V_nb)
    (X Y : Fld) (hX : CMDiff[V_nb] ∞ (T% X)) (hY : CMDiff[V_nb] ∞ (T% Y))
    (zX : D X p = 0) (zY : D Y p = 0)
    (z : TangentSpace I₀ p) :
    mvfderiv I₀ (fun q => homotheticBivector g D K q (X q) (Y q)) p z =
      g.form p (curvatureTensor D hs ht p (X p) (Y p) z) (K p) := by
  let c := chartAt E p
  have hc_at : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hpc : p ∈ c.source := mem_chart_source E p
  obtain ⟨Z, hZp, zZ, hZ_sm⟩ := NormalFrame.exists_normal_extension D c hc_at hpc z
  let Ω : Set M := W ∩ (V_nb ∩ c.source)
  have hΩ : IsOpen Ω := hW.inter (hV.inter c.open_source)
  have hpΩ : p ∈ Ω := ⟨hp, hpV, hpc⟩
  have hXΩ : CMDiff[Ω] ∞ (T% X) := hX.mono (inter_subset_right.trans inter_subset_left)
  have hYΩ : CMDiff[Ω] ∞ (T% Y) := hY.mono (inter_subset_right.trans inter_subset_left)
  have hZΩ : CMDiff[Ω] ∞ (T% Z) := hZ_sm.mono (inter_subset_right.trans inter_subset_right)
  have hKΩ : CMDiff[Ω] ∞ (T% K) := hK.1.mono inter_subset_left
  -- Helper for any pair `(A, B)` among `(X, Y, Z)` with zero covariant derivative at `p`.
  have hrate : ∀ (A B C : Fld),
      CMDiff[Ω] ∞ (T% A) → CMDiff[Ω] ∞ (T% B) →
      D A p = 0 → D B p = 0 →
      mvfderiv I₀ (fun q => homotheticBivector g D K q (A q) (B q)) p (C p) =
        g.form p (D (fun q => D K q (A q)) p (C p)) (B p) := by
    intro A B C hA hB dA0 dB0
    have hev : (fun q => homotheticBivector g D K q (A q) (B q)) =ᶠ[𝓝 p]
        (fun q => g.form q (D K q (A q)) (B q) - g.pairField A B q) := by
      filter_upwards [hΩ.mem_nhds hpΩ] with q hq
      have hd := covDeriv_homothetic_decomp_on g D hc ht hW hK hq.1 (A q) (B q)
      change homotheticBivector g D K q (A q) (B q) =
        g.form q (D K q (A q)) (B q) - g.form q (A q) (B q)
      linarith
    have hA_md : MDiffAt (T% A) p :=
      ((hA p hpΩ).contMDiffAt (hΩ.mem_nhds hpΩ)).mdifferentiableAt (by simp)
    have hB_md : MDiffAt (T% B) p :=
      ((hB p hpΩ).contMDiffAt (hΩ.mem_nhds hpΩ)).mdifferentiableAt (by simp)
    have hDA_md : MDiffAt (T% (fun q => D K q (A q))) p :=
      (covAction_mdifferentiable D hΩ (hs Ω hΩ) hpΩ K hKΩ).clm_bundle_apply hA_md
    have hpair1_md : MDiffAt (g.pairField (fun q => D K q (A q)) B) p :=
      g.pairField_mdifferentiableAt _ B p hDA_md hB_md
    have hpair2_zero : HasMFDerivAt I₀ 𝓘(ℝ, ℝ) (g.pairField A B) p 0 :=
      NormalFrame.pairField_zero_firstJet g D hc A B hA_md hB_md dA0 dB0
    change (mfderiv I₀ 𝓘(ℝ, ℝ) (fun q => homotheticBivector g D K q (A q) (B q)) p) (C p) = _
    rw [hev.mfderiv_eq]
    change mvfderiv I₀ (g.pairField (fun q => D K q (A q)) B - g.pairField A B) p (C p) = _
    rw [mvfderiv_sub hpair1_md hpair2_zero.mdifferentiableAt, sub_apply]
    have h20 : mvfderiv I₀ (g.pairField A B) p (C p) = 0 := by
      unfold mvfderiv; rw [hpair2_zero.mfderiv]; rfl
    rw [h20, sub_zero]
    have hleib := hc p (fun q => D K q (A q)) B hDA_md hB_md (C p)
    change mvfderiv I₀ (g.pairField (fun q => D K q (A q)) B) p (C p) = _ at hleib
    rw [hleib, dB0, zero_apply, map_zero, zero_apply, add_zero]
  -- Bracket of two point-normal extensions vanishes at `p` by torsion-freeness.
  have hbr_zero : ∀ (A B : Fld),
      CMDiff[Ω] ∞ (T% A) → CMDiff[Ω] ∞ (T% B) →
      D A p = 0 → D B p = 0 →
      g.form p (curvatureTensor D hs ht p (A p) (B p) (K p)) =
        g.form p (D (fun q => D K q (B q)) p (A p) - D (fun q => D K q (A q)) p (B p)) := by
    intro A B hA hB dA0 dB0
    rw [curvatureTensor_apply D hs ht hΩ hpΩ A B K hA hB hKΩ]
    have hA_md : MDiffAt (T% A) p :=
      ((hA p hpΩ).contMDiffAt (hΩ.mem_nhds hpΩ)).mdifferentiableAt (by simp)
    have hB_md : MDiffAt (T% B) p :=
      ((hB p hpΩ).contMDiffAt (hΩ.mem_nhds hpΩ)).mdifferentiableAt (by simp)
    have htor := D.torsion_eq_zero_iff.mp ht hA_md hB_md
    have hbr : VectorField.mlieBracket I₀ A B p = 0 := by
      rw [← htor, dB0, dA0]; simp
    change g.form p
      (D (fun q => D K q (B q)) p (A p) - D (fun q => D K q (A q)) p (B p) -
        D K p (VectorField.mlieBracket I₀ A B p)) = _
    rw [hbr, map_zero, sub_zero]
  have e1 : g.form p (curvatureTensor D hs ht p (Z p) (X p) (K p)) (Y p) =
      mvfderiv I₀ (fun q => homotheticBivector g D K q (X q) (Y q)) p (Z p) -
        mvfderiv I₀ (fun q => homotheticBivector g D K q (Z q) (Y q)) p (X p) := by
    rw [congrFun (congrArg DFunLike.coe (hbr_zero Z X hZΩ hXΩ zZ zX)) (Y p),
      map_sub, sub_apply,
      hrate X Y Z hXΩ hYΩ zX zY, hrate Z Y X hZΩ hYΩ zZ zY]
  have e2 : g.form p (curvatureTensor D hs ht p (Z p) (Y p) (K p)) (X p) =
      mvfderiv I₀ (fun q => homotheticBivector g D K q (Y q) (X q)) p (Z p) -
        mvfderiv I₀ (fun q => homotheticBivector g D K q (Z q) (X q)) p (Y p) := by
    rw [congrFun (congrArg DFunLike.coe (hbr_zero Z Y hZΩ hYΩ zZ zY)) (X p),
      map_sub, sub_apply,
      hrate Y X Z hYΩ hXΩ zY zX, hrate Z X Y hZΩ hXΩ zZ zX]
  have e3 : g.form p (curvatureTensor D hs ht p (X p) (Y p) (K p)) (Z p) =
      mvfderiv I₀ (fun q => homotheticBivector g D K q (Y q) (Z q)) p (X p) -
        mvfderiv I₀ (fun q => homotheticBivector g D K q (X q) (Z q)) p (Y p) := by
    rw [congrFun (congrArg DFunLike.coe (hbr_zero X Y hXΩ hYΩ zX zY)) (Z p),
      map_sub, sub_apply,
      hrate Y Z X hYΩ hZΩ zY zZ, hrate X Z Y hXΩ hZΩ zX zZ]
  have hskew_rate : ∀ (A B C : Fld),
      CMDiff[Ω] ∞ (T% A) → CMDiff[Ω] ∞ (T% B) →
      mvfderiv I₀ (fun q => homotheticBivector g D K q (B q) (A q)) p (C p) =
        -mvfderiv I₀ (fun q => homotheticBivector g D K q (A q) (B q)) p (C p) := by
    intro A B C hA hB
    have hsm : MDiffAt (fun q => homotheticBivector g D K q (A q) (B q)) p :=
      (homotheticBivector_field_contMDiffAt g D hs hΩ hpΩ K hKΩ A B
        ((hA p hpΩ).contMDiffAt (hΩ.mem_nhds hpΩ))
        ((hB p hpΩ).contMDiffAt (hΩ.mem_nhds hpΩ))).mdifferentiableAt (by simp)
    have hfun : (fun q => homotheticBivector g D K q (B q) (A q)) =
        -(fun q => homotheticBivector g D K q (A q) (B q)) := by
      funext q; exact homotheticBivector_skew g D K q (B q) (A q)
    rw [hfun, mvfderiv_neg, neg_apply]
  rw [hskew_rate X Y Z hXΩ hYΩ] at e2
  rw [hskew_rate Z Y X hZΩ hYΩ, hskew_rate Z X Y hZΩ hXΩ] at e3
  -- Combine `(e1 - e2 - e3)` using Riemann metric skew-symmetry and first Bianchi.
  have hR1 : g.form p (curvatureTensor D hs ht p (Z p) (X p) (K p)) (Y p) =
      -g.form p (curvatureTensor D hs ht p (Z p) (X p) (Y p)) (K p) :=
    curvatureTensor_metric_skew g D hc hs ht p (Z p) (X p) (K p) (Y p)
  have hR2 : g.form p (curvatureTensor D hs ht p (Z p) (Y p) (K p)) (X p) =
      g.form p (curvatureTensor D hs ht p (Y p) (Z p) (X p)) (K p) := by
    have hsk : curvatureTensor D hs ht p (Z p) (Y p) (K p) =
        -curvatureTensor D hs ht p (Y p) (Z p) (K p) :=
      curvature_skew D (extend E (Z p)) (extend E (Y p)) (extend E (K p)) p
    rw [hsk, map_neg, neg_apply,
      curvatureTensor_metric_skew g D hc hs ht p (Y p) (Z p) (K p) (X p), neg_neg]
  have hR3 : g.form p (curvatureTensor D hs ht p (X p) (Y p) (K p)) (Z p) =
      -g.form p (curvatureTensor D hs ht p (X p) (Y p) (Z p)) (K p) :=
    curvatureTensor_metric_skew g D hc hs ht p (X p) (Y p) (K p) (Z p)
  have hcyc : g.form p (curvatureTensor D hs ht p (X p) (Y p) (Z p)) (K p) +
      g.form p (curvatureTensor D hs ht p (Y p) (Z p) (X p)) (K p) +
      g.form p (curvatureTensor D hs ht p (Z p) (X p) (Y p)) (K p) = 0 := by
    have hb := congrArg (fun w => g.form p w (K p))
      (curvatureTensor_bianchi D hs ht p (X p) (Y p) (Z p))
    simpa only [map_add, add_apply, map_zero, zero_apply] using hb
  rw [hZp] at e1 e2 e3 hR1 hR2 hR3 hcyc
  linarith

end AmbientHomothety

section TransgressionRate

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I₀" => 𝓘(ℝ, E)
local notation "Fld" => PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M
local notation "Conn" => CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _)

/-- Ambient skew-symmetric transgression pairing
`B_p(u, v) = g(K, u) T[ω](K, v) - T[ω](K, u) g(K, v)`. -/
def transgressionBilin (g : LorentzianMetric I₀ M) (D : Conn) (K : Fld) (p : M)
    (u v : TangentSpace I₀ p) : ℝ :=
  let hbiv := homotheticBivector g.toPseudoRiemannianMetric D K p
  g.form p (K p) u * maxwellStress g p hbiv (K p) v -
    maxwellStress g p hbiv (K p) u * g.form p (K p) v

omit [CompleteSpace E] in
theorem transgressionBilin_skew (g : LorentzianMetric I₀ M) (D : Conn) (K : Fld) (p : M)
    (u v : TangentSpace I₀ p) :
    transgressionBilin g D K p u v = -transgressionBilin g D K p v u := by
  dsimp only [transgressionBilin]
  ring

omit [CompleteSpace E] in
theorem transgressionBilin_self (g : LorentzianMetric I₀ M) (D : Conn) (K : Fld) (p : M)
    (u : TangentSpace I₀ p) :
    transgressionBilin g D K p u u = 0 := by
  dsimp only [transgressionBilin]
  ring

omit [CompleteSpace E] in
/-- Representation of `traceContraction (g.musical q).symm (fun a c => L₁ a * L₂ c)` in any local
basis `B` via the inverse Gram matrix `(ChartMetricGram.gram g q B)⁻¹`. -/
private theorem traceContraction_product_in_basis
    (g : PseudoRiemannianMetric I₀ M) (q : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℝ (TangentSpace I₀ q))
    (L₁ L₂ : TangentSpace I₀ q →L[ℝ] ℝ) :
    traceContraction (g.musical q).symm (fun a c => L₁ a * L₂ c) =
      ∑ i : ι, ∑ j : ι, (ChartMetricGram.gram g q B)⁻¹ j i * L₁ (B i) * L₂ (B j) := by
  let R : Module.Dual ℝ (TangentSpace I₀ q) →ₗ[ℝ] TangentSpace I₀ q :=
    (g.musical q).symm.toLinearMap
  have htr := trace_contraction_product B R L₁.toLinearMap L₂.toLinearMap
  change traceContraction R (fun a c => L₁.toLinearMap a * L₂.toLinearMap c) = _
  rw [htr]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hR_repr : B.equivFun (R (B.coord i)) =
      fun j => (ChartMetricGram.gram g q B)⁻¹ j i := by
    rw [← ChartMetricGram.raise_components g q B (R (B.coord i))]
    have hpair : (fun k => g.form q (R (B.coord i)) (B k)) =
        fun k => if i = k then (1 : ℝ) else 0 := by
      funext k
      have hev := congrArg (fun l : Module.Dual ℝ (TangentSpace I₀ q) => l (B k))
        ((g.musical q).apply_symm_apply (B.coord i))
      change g.form q (R (B.coord i)) (B k) = (B.coord i) (B k) at hev
      rw [hev, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp only [eq_comm]
    rw [hpair]
    funext j
    simp [Matrix.mulVec, dotProduct]
  have hR_sum : R (B.coord i) =
      ∑ j : ι, ((ChartMetricGram.gram g q B)⁻¹ j i) • B j := by
    conv_lhs => rw [← B.sum_equivFun (R (B.coord i))]
    rw [hR_repr]
  change L₁ (B i) * L₂ (R (B.coord i)) = _
  rw [hR_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

omit [CompleteSpace E] in
private theorem bivectorNormSq_in_moving_basis
    (g : LorentzianMetric I₀ M) (q : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℝ (TangentSpace I₀ q))
    (F : TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ) :
    bivectorNormSq g q F =
      ∑ r : ι, ∑ s : ι, ∑ r' : ι, ∑ s' : ι,
        (ChartMetricGram.gram g.toPseudoRiemannianMetric q B)⁻¹ r' r *
        (ChartMetricGram.gram g.toPseudoRiemannianMetric q B)⁻¹ s' s *
        F (B r) (B s) * F (B r') (B s') := by
  unfold bivectorNormSq
  let Ginv := (ChartMetricGram.gram g.toPseudoRiemannianMetric q B)⁻¹
  have hinner (a c : TangentSpace I₀ q) :
      traceContraction (g.toPseudoRiemannianMetric.musical q).symm (fun u v => F a u * F c v) =
        ∑ s : ι, ∑ s' : ι, Ginv s' s * F a (B s) * F c (B s') :=
    traceContraction_product_in_basis g.toPseudoRiemannianMetric q B (F a) (F c)
  simp_rw [hinner]
  let R := (g.toPseudoRiemannianMetric.musical q).symm.toLinearMap
  change traceContraction R (fun a c => ∑ s : ι, ∑ s' : ι, Ginv s' s * F a (B s) * F c (B s')) = _
  rw [trace_contraction_sum]
  simp_rw [trace_contraction_sum]
  have hterm (s s' : ι) :
      traceContraction R (fun a c => Ginv s' s * F a (B s) * F c (B s')) =
        ∑ r : ι, ∑ r' : ι, Ginv r' r * Ginv s' s * F (B r) (B s) * F (B r') (B s') := by
    let Ls : TangentSpace I₀ q →L[ℝ] ℝ := F.flip (B s)
    let Ls' : TangentSpace I₀ q →L[ℝ] ℝ := F.flip (B s')
    have hpull :
        traceContraction R (fun a c => Ginv s' s * F a (B s) * F c (B s')) =
          Ginv s' s * traceContraction (g.toPseudoRiemannianMetric.musical q).symm
            (fun a c => Ls a * Ls' c) := by
      unfold traceContraction
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [Ls, Ls', R]
      ring
    rw [hpull, traceContraction_product_in_basis g.toPseudoRiemannianMetric q B Ls Ls',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    dsimp [Ls, Ls', Ginv]
    ring
  simp_rw [hterm]
  calc
    (∑ s : ι, ∑ s' : ι, ∑ r : ι, ∑ r' : ι, Ginv r' r * Ginv s' s * F (B r) (B s) * F (B r') (B s'))
      = ∑ s' : ι, ∑ s : ι, ∑ r : ι, ∑ r' : ι, Ginv r' r * Ginv s' s * F (B r) (B s) * F (B r') (B s') := by
        rw [Finset.sum_comm]
    _ = ∑ s' : ι, ∑ r : ι, ∑ s : ι, ∑ r' : ι, Ginv r' r * Ginv s' s * F (B r) (B s) * F (B r') (B s') :=
        Finset.sum_congr rfl fun s' _ => by rw [Finset.sum_comm]
    _ = ∑ r : ι, ∑ s' : ι, ∑ s : ι, ∑ r' : ι, Ginv r' r * Ginv s' s * F (B r) (B s) * F (B r') (B s') := by
        rw [Finset.sum_comm]
    _ = ∑ r : ι, ∑ s : ι, ∑ s' : ι, ∑ r' : ι, Ginv r' r * Ginv s' s * F (B r) (B s) * F (B r') (B s') :=
        Finset.sum_congr rfl fun r _ => by rw [Finset.sum_comm]
    _ = ∑ r : ι, ∑ s : ι, ∑ r' : ι, ∑ s' : ι, Ginv r' r * Ginv s' s * F (B r) (B s) * F (B r') (B s') :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [Finset.sum_comm]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem same_double_sum {ι : Type*} [Fintype ι] (p : M)
    (R C : ι → ι → M → ℝ) (F : ι → ι → M → ℝ)
    (hRC : ∀ i j, ScalarFirstJet.Same I₀ p (R j i) (C j i))
    (hF : ∀ i j, MDiffAt (F i j) p) :
    ScalarFirstJet.Same I₀ p
      (∑ i : ι, ∑ j : ι, fun q => R j i q * F i j q)
      (∑ i : ι, ∑ j : ι, fun q => C j i q * F i j q) :=
  ScalarFirstJet.Same.sum fun i => ScalarFirstJet.Same.sum fun j =>
    (hRC i j).mul (ScalarFirstJet.Same.self (hF i j))

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem same_quadruple_sum {ι : Type*} [Fintype ι] (p : M)
    (R C : ι → ι → M → ℝ) (F : ι → ι → M → ℝ)
    (hRC : ∀ i j, ScalarFirstJet.Same I₀ p (R j i) (C j i))
    (hF : ∀ i j, MDiffAt (F i j) p) :
    ScalarFirstJet.Same I₀ p
      (∑ r : ι, ∑ s : ι, ∑ r' : ι, ∑ s' : ι,
        fun q => (R r' r q * R s' s q) * (F r s q * F r' s' q))
      (∑ r : ι, ∑ s : ι, ∑ r' : ι, ∑ s' : ι,
        fun q => (C r' r q * C s' s q) * (F r s q * F r' s' q)) :=
  ScalarFirstJet.Same.sum fun r => ScalarFirstJet.Same.sum fun s =>
    ScalarFirstJet.Same.sum fun r' => ScalarFirstJet.Same.sum fun s' =>
      ((hRC r r').mul (hRC s s')).mul (ScalarFirstJet.Same.self ((hF r s).mul (hF r' s')))

/-- Exact first-jet derivative of `q ↦ maxwellStress g q (hbiv q) (Y q) (Z q)` at `p ∈ W` in a
signed orthonormal basis `b` with point-normal extensions `X i` (`X i p = b i`, `D (X i) p = 0`),
valid for smooth fields `Y, Z` near `p`. -/
theorem maxwellStress_homothetic_firstJet
    (g : LorentzianMetric I₀ M) (D : Conn)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {K : Fld} {W : Set M} (hW : IsOpen W)
    (hK : IsIntrinsicHomotheticOn g.toPseudoRiemannianMetric K W)
    {p : M} (hp : p ∈ W)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I₀ p))
    (hf : ∀ i j, g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0)
    {V_nb : Set M} (hV : IsOpen V_nb) (hpV : p ∈ V_nb)
    (X : Fin 4 → Fld) (hX_sm : ∀ i, CMDiff[V_nb] ∞ (T% (X i)))
    (hXp : ∀ i, X i p = b i) (zX : ∀ i, D (X i) p = 0)
    (Y Z : Fld) (hY_sm : CMDiff[V_nb] ∞ (T% Y)) (hZ_sm : CMDiff[V_nb] ∞ (T% Z))
    (t : TangentSpace I₀ p) :
    MDiffAt (fun q => maxwellStress g q
      (homotheticBivector g.toPseudoRiemannianMetric D K q) (Y q) (Z q)) p ∧
    mvfderiv I₀ (fun q => maxwellStress g q
      (homotheticBivector g.toPseudoRiemannianMetric D K q) (Y q) (Z q)) p t =
      maxwellStress g p (homotheticBivector g.toPseudoRiemannianMetric D K p) (D Y p t) (Z p) +
      maxwellStress g p (homotheticBivector g.toPseudoRiemannianMetric D K p) (Y p) (D Z p t) +
      (∑ i : Fin 4, BelRobinson.weight i *
        ((∑ r : Fin 4, BelRobinson.weight r * g.form p (Y p) (b r) *
            g.form p (curvatureTensor D hs ht p (b r) (b i) t) (K p)) *
          homotheticBivector g.toPseudoRiemannianMetric D K p (Z p) (b i) +
          homotheticBivector g.toPseudoRiemannianMetric D K p (Y p) (b i) *
          (∑ r : Fin 4, BelRobinson.weight r * g.form p (Z p) (b r) *
            g.form p (curvatureTensor D hs ht p (b r) (b i) t) (K p)))) -
      (1 / 2 : ℝ) * g.form p (Y p) (Z p) *
        (∑ r : Fin 4, ∑ s : Fin 4,
          BelRobinson.weight r * BelRobinson.weight s *
            homotheticBivector g.toPseudoRiemannianMetric D K p (b r) (b s) *
            g.form p (curvatureTensor D hs ht p (b r) (b s) t) (K p)) := by
  classical
  let hbiv := homotheticBivector g.toPseudoRiemannianMetric D K
  have hX_md (i : Fin 4) : MDiffAt (T% (X i)) p :=
    ((hX_sm i p hpV).contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (by simp)
  have hY_md : MDiffAt (T% Y) p :=
    ((hY_sm p hpV).contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (by simp)
  have hZ_md : MDiffAt (T% Z) p :=
    ((hZ_sm p hpV).contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (by simp)
  obtain ⟨hne, hjet⟩ := NormalFrame.moving_frame_metric g.toPseudoRiemannianMetric D hc b X hXp hX_md zX
  let G : M → Matrix (Fin 4) (Fin 4) ℝ := fun q i j => g.form q (X i q) (X j q)
  let R_inv (i j : Fin 4) : M → ℝ := fun q => (G q)⁻¹ i j
  have hGp_diag (i j : Fin 4) : (G p) i j = if i = j then BelRobinson.weight i else 0 := by
    simp [G, hXp, hf]
  have hGinv_p (i j : Fin 4) : (G p)⁻¹ i j = if i = j then BelRobinson.weight i else 0 := by
    let D_mat : Matrix (Fin 4) (Fin 4) ℝ := fun r s => if r = s then BelRobinson.weight r else 0
    have hG_eq : G p = D_mat := Matrix.ext hGp_diag
    have hD_sq : D_mat * D_mat = 1 := by
      ext r s
      simp only [D_mat, Matrix.mul_apply, Fin.sum_univ_four, BelRobinson.weight,
        Matrix.one_apply]
      fin_cases r <;> fin_cases s <;> norm_num
    have hinv_eq : D_mat⁻¹ = D_mat := Matrix.inv_eq_right_inv hD_sq
    rw [hG_eq, hinv_eq]
  let C_inv (i j : Fin 4) : M → ℝ := fun _ => if i = j then BelRobinson.weight i else 0
  have hsame_inv (i j : Fin 4) : ScalarFirstJet.Same I₀ p (R_inv i j) (C_inv i j) := by
    have h := ScalarFirstJet.Same.const_of_zero (hjet i j)
    change ScalarFirstJet.Same I₀ p (R_inv i j) (fun _ => (G p)⁻¹ i j) at h
    simpa only [C_inv, hGinv_p] using h
  let Ω : Set M := W ∩ V_nb
  have hΩ : IsOpen Ω := hW.inter hV
  have hpΩ : p ∈ Ω := ⟨hp, hpV⟩
  have hKΩ : CMDiff[Ω] ∞ (T% K) := hK.1.mono inter_subset_left
  let U_fld (i : Fin 4) : M → ℝ := fun q => hbiv q (Y q) (X i q)
  let W_fld (i : Fin 4) : M → ℝ := fun q => hbiv q (Z q) (X i q)
  let F_fld (r s : Fin 4) : M → ℝ := fun q => hbiv q (X r q) (X s q)
  have hu_md (i : Fin 4) : MDiffAt (U_fld i) p :=
    (homotheticBivector_field_contMDiffAt g.toPseudoRiemannianMetric D hs hΩ hpΩ K hKΩ Y (X i)
      ((hY_sm p hpV).contMDiffAt (hV.mem_nhds hpV))
      ((hX_sm i p hpV).contMDiffAt (hV.mem_nhds hpV))).mdifferentiableAt (by simp)
  have hw_md (i : Fin 4) : MDiffAt (W_fld i) p :=
    (homotheticBivector_field_contMDiffAt g.toPseudoRiemannianMetric D hs hΩ hpΩ K hKΩ Z (X i)
      ((hZ_sm p hpV).contMDiffAt (hV.mem_nhds hpV))
      ((hX_sm i p hpV).contMDiffAt (hV.mem_nhds hpV))).mdifferentiableAt (by simp)
  have hf_md (r s : Fin 4) : MDiffAt (F_fld r s) p :=
    (homotheticBivector_field_contMDiffAt g.toPseudoRiemannianMetric D hs hΩ hpΩ K hKΩ (X r) (X s)
      ((hX_sm r p hpV).contMDiffAt (hV.mem_nhds hpV))
      ((hX_sm s p hpV).contMDiffAt (hV.mem_nhds hpV))).mdifferentiableAt (by simp)
  have dF_fld (r s : Fin 4) :
      mvfderiv I₀ (F_fld r s) p t =
        g.form p (curvatureTensor D hs ht p (b r) (b s) t) (K p) := by
    have hk := homotheticBivector_kostant_on_normal g.toPseudoRiemannianMetric D hc ht hs hW hK hp
      hV hpV (X r) (X s) (hX_sm r) (hX_sm s) (zX r) (zX s) t
    simpa only [F_fld, hbiv, hXp] using hk
  -- Derivative of `hbiv q (A q) (X i q)` for any smooth `A` by expanding `A` in the moving frame `X`.
  have d_slot : ∀ (A : Fld), CMDiff[V_nb] ∞ (T% A) → ∀ i : Fin 4,
      mvfderiv I₀ (fun q => hbiv q (A q) (X i q)) p t =
        hbiv p (D A p t) (b i) +
          ∑ r : Fin 4, BelRobinson.weight r * g.form p (A p) (b r) *
            g.form p (curvatureTensor D hs ht p (b r) (b i) t) (K p) := by
    intro A hA_sm i
    have hA_md : MDiffAt (T% A) p :=
      ((hA_sm p hpV).contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (by simp)
    let cA (r : Fin 4) : M → ℝ := fun q =>
      ∑ m : Fin 4, R_inv r m q * g.form q (A q) (X m q)
    have hev_A : (fun q => hbiv q (A q) (X i q)) =ᶠ[𝓝 p]
        (∑ r : Fin 4, fun q => cA r q * F_fld r i q) := by
      filter_upwards [hne] with q ⟨B, hB⟩
      have hG_q : ChartMetricGram.gram g.toPseudoRiemannianMetric q B = G q := by
        ext r s; simp [ChartMetricGram.gram, G, hB]
      have hA_sum : A q = ∑ r : Fin 4, (cA r q) • X r q := by
        conv_lhs => rw [← B.sum_equivFun (A q)]
        rw [← ChartMetricGram.raise_components g.toPseudoRiemannianMetric q B (A q), hG_q]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hB r]
        congr 1
        simp [cA, R_inv, Matrix.mulVec, dotProduct, hB]
      simp only [Finset.sum_apply, F_fld]
      conv_lhs => rw [hA_sum]
      simp only [Fin.sum_univ_four, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    have hpairA_md (m : Fin 4) : MDiffAt (g.toPseudoRiemannianMetric.pairField A (X m)) p :=
      g.toPseudoRiemannianMetric.pairField_mdifferentiableAt A (X m) p hA_md (hX_md m)
    have hsame_cA (r : Fin 4) :
        ScalarFirstJet.Same I₀ p (cA r)
          (∑ m : Fin 4, fun q => C_inv r m q * g.toPseudoRiemannianMetric.pairField A (X m) q) :=
      ScalarFirstJet.Same.sum fun m =>
        (hsame_inv r m).mul (ScalarFirstJet.Same.self (hpairA_md m))
    have hsame_sum :
        ScalarFirstJet.Same I₀ p (∑ r : Fin 4, fun q => cA r q * F_fld r i q)
          (∑ r : Fin 4, fun q =>
            (∑ m : Fin 4, C_inv r m q * g.toPseudoRiemannianMetric.pairField A (X m) q) *
              F_fld r i q) :=
      ScalarFirstJet.Same.sum fun r => (hsame_cA r).mul (ScalarFirstJet.Same.self (hf_md r i))
    have htot := (ScalarFirstJet.Same.of_eventually hev_A hsame_sum.differentiable_left).trans
      hsame_sum
    rw [htot.derivative t]
    let term (r : Fin 4) : M → ℝ := fun q =>
      (∑ m : Fin 4, C_inv r m q * g.toPseudoRiemannianMetric.pairField A (X m) q) * F_fld r i q
    have hcoef_eq (r : Fin 4) :
        (fun q => ∑ m : Fin 4, C_inv r m q * g.toPseudoRiemannianMetric.pairField A (X m) q) =
          fun q => BelRobinson.weight r * g.toPseudoRiemannianMetric.pairField A (X r) q := by
      funext q
      rw [Finset.sum_eq_single r]
      · simp [C_inv]
      · intro m _ hmr; simp [C_inv, Ne.symm hmr]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    have hterm_eq : (∑ r : Fin 4, term r) =
        ∑ r : Fin 4, fun q =>
          (BelRobinson.weight r * g.toPseudoRiemannianMetric.pairField A (X r) q) *
            F_fld r i q := by
      funext q
      simp only [Finset.sum_apply, term]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [congrFun (hcoef_eq r) q]
    change mvfderiv I₀ (∑ r : Fin 4, term r) p t = _
    rw [hterm_eq]
    have hsub_md (r : Fin 4) :
        MDiffAt (fun q =>
          (BelRobinson.weight r * g.toPseudoRiemannianMetric.pairField A (X r) q) *
            F_fld r i q) p :=
      (mdifferentiableAt_const.mul (hpairA_md r)).mul (hf_md r i)
    rw [ScalarFirstJet.rate_sum _ hsub_md]
    have hDA_decomp :
        D A p t = ∑ r : Fin 4, (BelRobinson.weight r * g.form p (D A p t) (b r)) • b r := by
      obtain ⟨hd, _⟩ := vec_decomp_signed_basis g b hf (D A p t)
      conv_lhs => rw [hd]
      simp only [Fin.sum_univ_four, BelRobinson.weight, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      norm_num
    have hω_DA :
        hbiv p (D A p t) (b i) =
          ∑ r : Fin 4, BelRobinson.weight r * g.form p (D A p t) (b r) * hbiv p (b r) (b i) := by
      conv_lhs => rw [hDA_decomp]
      simp only [Fin.sum_univ_four, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        mul_assoc]
    rw [hω_DA, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    let c_pair : M → ℝ :=
      (fun _ : M => BelRobinson.weight r) * g.toPseudoRiemannianMetric.pairField A (X r)
    have hc_md : MDiffAt c_pair p :=
      mdifferentiableAt_const.mul (hpairA_md r)
    change mvfderiv I₀ (c_pair * F_fld r i) p t = _
    rw [mvfderiv_mul hc_md (hf_md r i)]
    have hdc : mvfderiv I₀ c_pair p t =
        BelRobinson.weight r * g.form p (D A p t) (b r) := by
      dsimp only [c_pair]
      rw [mvfderiv_mul mdifferentiableAt_const (hpairA_md r)]
      simp only [mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul]
      have hleib := hc p A (X r) hA_md (hX_md r) t
      change mvfderiv I₀ (g.toPseudoRiemannianMetric.pairField A (X r)) p t = _ at hleib
      rw [hleib, zX r, hXp r, zero_apply, map_zero, zero_apply, add_zero]
    simp only [add_apply, smul_apply, smul_eq_mul, hdc, dF_fld r i, F_fld, hXp,
      c_pair, PseudoRiemannianMetric.pairField, Pi.mul_apply]
    ring
  have dU (i : Fin 4) := d_slot Y hY_sm i
  have dW (i : Fin 4) := d_slot Z hZ_sm i
  have hpairYZ_md : MDiffAt (g.toPseudoRiemannianMetric.pairField Y Z) p :=
    g.toPseudoRiemannianMetric.pairField_mdifferentiableAt Y Z p hY_md hZ_md
  let quarter_pair : M → ℝ :=
    (fun _ : M => (1 / 4 : ℝ)) * g.toPseudoRiemannianMetric.pairField Y Z
  have hquarter_md : MDiffAt quarter_pair p :=
    mdifferentiableAt_const.mul hpairYZ_md
  -- Express `maxwellStress` on `𝓝 p` in the moving frame `X` and freeze `R_inv` to `C_inv`.
  have hev_stress :
      (fun q => maxwellStress g q (hbiv q) (Y q) (Z q)) =ᶠ[𝓝 p]
        ((∑ i : Fin 4, ∑ j : Fin 4, fun q => R_inv j i q * (U_fld i q * W_fld j q)) -
          quarter_pair *
            (∑ r : Fin 4, ∑ s : Fin 4, ∑ r' : Fin 4, ∑ s' : Fin 4,
              fun q => (R_inv r' r q * R_inv s' s q) * (F_fld r s q * F_fld r' s' q))) := by
    filter_upwards [hne] with q ⟨B, hB⟩
    have hG_q : ChartMetricGram.gram g.toPseudoRiemannianMetric q B = G q := by
      ext r s; simp [ChartMetricGram.gram, G, hB]
    dsimp only [maxwellStress, quarter_pair]
    rw [traceContraction_product_in_basis g.toPseudoRiemannianMetric q B (hbiv q (Y q)) (hbiv q (Z q)),
      bivectorNormSq_in_moving_basis g q B (hbiv q), hG_q]
    simp only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, R_inv, U_fld, W_fld, F_fld, hB,
      PseudoRiemannianMetric.pairField, mul_assoc]
  have hsame_quad :
      ScalarFirstJet.Same I₀ p
        (∑ i : Fin 4, ∑ j : Fin 4, fun q => R_inv j i q * (U_fld i q * W_fld j q))
        (∑ i : Fin 4, ∑ j : Fin 4, fun q => C_inv j i q * (U_fld i q * W_fld j q)) :=
    same_double_sum p R_inv C_inv (fun i j q => U_fld i q * W_fld j q)
      (fun i j => hsame_inv j i) (fun i j => (hu_md i).mul (hw_md j))
  have hsame_norm :
      ScalarFirstJet.Same I₀ p
        (∑ r : Fin 4, ∑ s : Fin 4, ∑ r' : Fin 4, ∑ s' : Fin 4,
          fun q => (R_inv r' r q * R_inv s' s q) * (F_fld r s q * F_fld r' s' q))
        (∑ r : Fin 4, ∑ s : Fin 4, ∑ r' : Fin 4, ∑ s' : Fin 4,
          fun q => (C_inv r' r q * C_inv s' s q) * (F_fld r s q * F_fld r' s' q)) :=
    same_quadruple_sum p R_inv C_inv F_fld (fun i j => hsame_inv j i) hf_md
  have hsame_rhs := hsame_quad.sub ((ScalarFirstJet.Same.self hquarter_md).mul hsame_norm)
  have hsame_all :=
    (ScalarFirstJet.Same.of_eventually hev_stress hsame_rhs.differentiable_left).trans hsame_rhs
  refine ⟨hsame_all.differentiable_left, ?_⟩
  rw [hsame_all.derivative t]
  -- Simplify the frozen quadratic and norm sums before differentiating.
  let Q_frozen : M → ℝ :=
    ∑ i : Fin 4, (fun _ : M => BelRobinson.weight i) * (U_fld i * W_fld i)
  let N_frozen : M → ℝ :=
    ∑ r : Fin 4, ∑ s : Fin 4,
      (fun _ : M => BelRobinson.weight r * BelRobinson.weight s) * (F_fld r s * F_fld r s)
  have hquad_eq :
      (∑ i : Fin 4, ∑ j : Fin 4, fun q => C_inv j i q * (U_fld i q * W_fld j q)) = Q_frozen := by
    funext q
    simp only [Q_frozen, Finset.sum_apply, Pi.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [C_inv]
    · intro j _ hji; simp [C_inv, hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hnorm_eq :
      (∑ r : Fin 4, ∑ s : Fin 4, ∑ r' : Fin 4, ∑ s' : Fin 4,
        fun q => (C_inv r' r q * C_inv s' s q) * (F_fld r s q * F_fld r' s' q)) = N_frozen := by
    funext q
    simp only [N_frozen, Finset.sum_apply, Pi.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp [C_inv]
      · intro s' _ hs'; simp [C_inv, hs']
      · intro hs0; exact (hs0 (Finset.mem_univ s)).elim
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun s' _ => ?_
      simp [C_inv, hr']
    · intro hr0; exact (hr0 (Finset.mem_univ r)).elim
  rw [hquad_eq, hnorm_eq]
  have hQ_md : MDiffAt Q_frozen p :=
    MDifferentiableAt.sum fun i _ => mdifferentiableAt_const.mul ((hu_md i).mul (hw_md i))
  have hN_md : MDiffAt N_frozen p :=
    MDifferentiableAt.sum fun r _ => MDifferentiableAt.sum fun s _ =>
      mdifferentiableAt_const.mul ((hf_md r s).mul (hf_md r s))
  rw [mvfderiv_sub hQ_md (hquarter_md.mul hN_md), sub_apply,
    mvfderiv_mul hquarter_md hN_md, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have hd_quarter : mvfderiv I₀ quarter_pair p t =
      (1 / 4 : ℝ) * (g.form p (D Y p t) (Z p) + g.form p (Y p) (D Z p t)) := by
    dsimp only [quarter_pair]
    rw [mvfderiv_mul mdifferentiableAt_const hpairYZ_md]
    simp only [mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul]
    have hleib := hc p Y Z hY_md hZ_md t
    change mvfderiv I₀ (g.toPseudoRiemannianMetric.pairField Y Z) p t = _ at hleib
    rw [hleib, g.symmetric p (D Z p t) (Y p)]
  have hd_Q : mvfderiv I₀ Q_frozen p t =
      ∑ i : Fin 4, BelRobinson.weight i *
        (mvfderiv I₀ (U_fld i) p t * hbiv p (Z p) (b i) +
          hbiv p (Y p) (b i) * mvfderiv I₀ (W_fld i) p t) := by
    dsimp only [Q_frozen]
    rw [ScalarFirstJet.rate_sum _ (fun i => mdifferentiableAt_const.mul ((hu_md i).mul (hw_md i)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mvfderiv_mul mdifferentiableAt_const ((hu_md i).mul (hw_md i)),
      mvfderiv_mul (hu_md i) (hw_md i)]
    simp only [mvfderiv_const, smul_zero, add_zero,
      add_apply, smul_apply, smul_eq_mul, U_fld, W_fld, hXp]
    ring
  have hd_N : mvfderiv I₀ N_frozen p t =
      2 * ∑ r : Fin 4, ∑ s : Fin 4,
        BelRobinson.weight r * BelRobinson.weight s * hbiv p (b r) (b s) *
          g.form p (curvatureTensor D hs ht p (b r) (b s) t) (K p) := by
    dsimp only [N_frozen]
    rw [ScalarFirstJet.rate_sum _ (fun r => MDifferentiableAt.sum fun s _ =>
      mdifferentiableAt_const.mul ((hf_md r s).mul (hf_md r s)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ScalarFirstJet.rate_sum _ (fun s =>
      mdifferentiableAt_const.mul ((hf_md r s).mul (hf_md r s))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mvfderiv_mul mdifferentiableAt_const ((hf_md r s).mul (hf_md r s)),
      mvfderiv_mul (hf_md r s) (hf_md r s)]
    simp only [mvfderiv_const, smul_zero, add_zero,
      add_apply, smul_apply, smul_eq_mul, dF_fld r s, F_fld, hXp]
    ring
  have hN_val : N_frozen p = bivectorNormSq g p (hbiv p) := by
    rw [bivectorNormSq_in_signed_basis g b hf (hbiv p)]
    simp only [N_frozen, F_fld, Finset.sum_apply, Pi.mul_apply, hXp]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hd_Q, hd_quarter, hd_N, hN_val]
  have hd_Q_split :
      (∑ i : Fin 4, BelRobinson.weight i *
        (mvfderiv I₀ (U_fld i) p t * hbiv p (Z p) (b i) +
          hbiv p (Y p) (b i) * mvfderiv I₀ (W_fld i) p t)) =
      (∑ i : Fin 4, BelRobinson.weight i * hbiv p (D Y p t) (b i) * hbiv p (Z p) (b i)) +
      (∑ i : Fin 4, BelRobinson.weight i * hbiv p (Y p) (b i) * hbiv p (D Z p t) (b i)) +
      (∑ i : Fin 4, BelRobinson.weight i *
        ((∑ r : Fin 4, BelRobinson.weight r * g.form p (Y p) (b r) *
            g.form p (curvatureTensor D hs ht p (b r) (b i) t) (K p)) * hbiv p (Z p) (b i) +
          hbiv p (Y p) (b i) *
            (∑ r : Fin 4, BelRobinson.weight r * g.form p (Z p) (b r) *
              g.form p (curvatureTensor D hs ht p (b r) (b i) t) (K p)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dU i, dW i]
    ring
  rw [hd_Q_split]
  dsimp only [maxwellStress, quarter_pair, PseudoRiemannianMetric.pairField, Pi.mul_apply]
  rw [single_contraction_in_signed_basis g b hf (hbiv p) (D Y p t) (Z p),
    single_contraction_in_signed_basis g b hf (hbiv p) (Y p) (D Z p t)]
  dsimp only [hbiv]
  ring

/-- **Four-dimensional vacuum transgression spatial divergence identity**:
for any signed orthonormal basis `b` at `p ∈ W` (`Ric(g) = 0` and `ℒ_K g = 2 g` on `W`) and
point-normal extensions `X i` (`X i p = b i`, `D (X i) p = 0`),
`∑ k : Fin 3, mvfderiv (q ↦ transgressionBilin g D K q (X k.succ q) (X 0 q)) p (b k.succ) =
 4 * maxwellStress g p (hbiv p) (b 0) (K p)`. -/
theorem transgression_spatial_rate_eq_four_maxwellStress
    (g : LorentzianMetric I₀ M) (D : Conn)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    {K : Fld} {W : Set M} (hW : IsOpen W)
    (hvac : ∀ q ∈ W, ricciTensor D hs ht q = 0)
    (hK : IsIntrinsicHomotheticOn g.toPseudoRiemannianMetric K W)
    {p : M} (hp : p ∈ W)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I₀ p))
    (hf : ∀ i j, g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0)
    {V_nb : Set M} (hV : IsOpen V_nb) (hpV : p ∈ V_nb)
    (X : Fin 4 → Fld) (hX_sm : ∀ i, CMDiff[V_nb] ∞ (T% (X i)))
    (hXp : ∀ i, X i p = b i) (zX : ∀ i, D (X i) p = 0) :
    ∑ k : Fin 3,
      mvfderiv I₀ (fun q => transgressionBilin g D K q (X k.succ q) (X 0 q)) p (b k.succ) =
      4 * maxwellStress g p (homotheticBivector g.toPseudoRiemannianMetric D K p) (b 0) (K p) := by
  let hbiv := homotheticBivector g.toPseudoRiemannianMetric D K
  let Ω : Set M := W ∩ V_nb
  have hΩ : IsOpen Ω := hW.inter hV
  have hpΩ : p ∈ Ω := ⟨hp, hpV⟩
  have hKΩ : CMDiff[Ω] ∞ (T% K) := hK.1.mono inter_subset_left
  have hXΩ (i : Fin 4) : CMDiff[Ω] ∞ (T% (X i)) := (hX_sm i).mono inter_subset_right
  have hK_md : MDiffAt (T% K) p :=
    ((hK.1 p hp).contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp)
  have hX_md (i : Fin 4) : MDiffAt (T% (X i)) p :=
    ((hX_sm i p hpV).contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (by simp)
  -- Since `transgressionBilin g D K q (X 0 q) (X 0 q) = 0` for all `q`, the `a = 0` term vanishes.
  have h3_eq_4 :
      (∑ k : Fin 3,
        mvfderiv I₀ (fun q => transgressionBilin g D K q (X k.succ q) (X 0 q)) p (b k.succ)) =
      ∑ a : Fin 4, BelRobinson.weight a *
        mvfderiv I₀ (fun q => transgressionBilin g D K q (X a q) (X 0 q)) p (b a) := by
    symm
    rw [Fin.sum_univ_succ]
    have h0_fun : (fun q => transgressionBilin g D K q (X 0 q) (X 0 q)) = fun _ => (0 : ℝ) := by
      funext q; exact transgressionBilin_self g D K q (X 0 q)
    have h0_rate : mvfderiv I₀ (fun q => transgressionBilin g D K q (X 0 q) (X 0 q)) p (b 0) = 0 := by
      rw [h0_fun, mvfderiv_const]; rfl
    rw [h0_rate, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hw1 : BelRobinson.weight k.succ = 1 := by fin_cases k <;> rfl
    rw [hw1, one_mul]
  rw [h3_eq_4]
  -- Evaluate each `a : Fin 4` derivative via product rule.
  have hd_gKX (a m : Fin 4) :
      mvfderiv I₀ (g.toPseudoRiemannianMetric.pairField K (X m)) p (b a) =
        g.form p (b a) (b m) + hbiv p (b a) (b m) := by
    have hleib := hc p K (X m) hK_md (hX_md m) (b a)
    change mvfderiv I₀ (g.toPseudoRiemannianMetric.pairField K (X m)) p (b a) = _ at hleib
    rw [hleib, zX m, hXp m, zero_apply, map_zero, zero_apply, add_zero]
    exact covDeriv_homothetic_decomp_on g.toPseudoRiemannianMetric D hc ht hW hK hp (b a) (b m)
  have hjet_T0 (a : Fin 4) := maxwellStress_homothetic_firstJet g D hc ht hs hW hK hp b hf
    hΩ hpΩ X hXΩ hXp zX K (X 0) hKΩ (hXΩ 0) (b a)
  have hjet_Ta (a : Fin 4) := maxwellStress_homothetic_firstJet g D hc ht hs hW hK hp b hf
    hΩ hpΩ X hXΩ hXp zX K (X a) hKΩ (hXΩ a) (b a)
  have hpairK_md (m : Fin 4) : MDiffAt (g.toPseudoRiemannianMetric.pairField K (X m)) p :=
    g.toPseudoRiemannianMetric.pairField_mdifferentiableAt K (X m) p hK_md (hX_md m)
  have hterm (a : Fin 4) :
      mvfderiv I₀ (fun q => transgressionBilin g D K q (X a q) (X 0 q)) p (b a) =
        mvfderiv I₀ (g.toPseudoRiemannianMetric.pairField K (X a)) p (b a) *
          maxwellStress g p (hbiv p) (K p) (b 0) +
        g.form p (K p) (b a) *
          mvfderiv I₀ (fun q => maxwellStress g q (hbiv q) (K q) (X 0 q)) p (b a) -
        (mvfderiv I₀ (fun q => maxwellStress g q (hbiv q) (K q) (X a q)) p (b a) *
          g.form p (K p) (b 0) +
        maxwellStress g p (hbiv p) (K p) (b a) *
          mvfderiv I₀ (g.toPseudoRiemannianMetric.pairField K (X 0)) p (b a)) := by
    have hfun : (fun q => transgressionBilin g D K q (X a q) (X 0 q)) =
        g.toPseudoRiemannianMetric.pairField K (X a) *
          (fun q => maxwellStress g q (hbiv q) (K q) (X 0 q)) -
        (fun q => maxwellStress g q (hbiv q) (K q) (X a q)) *
          g.toPseudoRiemannianMetric.pairField K (X 0) := rfl
    rw [hfun,
      mvfderiv_sub ((hpairK_md a).mul (hjet_T0 a).1) ((hjet_Ta a).1.mul (hpairK_md 0)),
      sub_apply,
      mvfderiv_mul (hpairK_md a) (hjet_T0 a).1,
      mvfderiv_mul (hjet_Ta a).1 (hpairK_md 0)]
    simp only [add_apply, smul_apply, smul_eq_mul, PseudoRiemannianMetric.pairField, hXp]
    ring
  simp_rw [hterm]
  -- Decompose `D K p u = u + ∑ c, (weight c * hbiv p u (b c)) • b c`.
  have hDK_vec (u : TangentSpace I₀ p) :
      D K p u = u + ∑ c : Fin 4, (BelRobinson.weight c * hbiv p u (b c)) • b c := by
    obtain ⟨hd, _⟩ := vec_decomp_signed_basis g b hf (D K p u - u)
    have hpair_diff (c : Fin 4) : g.form p (D K p u - u) (b c) = hbiv p u (b c) := by
      rw [map_sub, sub_apply,
        covDeriv_homothetic_decomp_on g.toPseudoRiemannianMetric D hc ht hW hK hp u (b c)]
      ring
    have hdiff : D K p u - u = ∑ c : Fin 4, (BelRobinson.weight c * hbiv p u (b c)) • b c := by
      conv_lhs => rw [hd]
      simp_rw [hpair_diff]
      simp only [Fin.sum_univ_four, BelRobinson.weight, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      norm_num
    exact eq_add_of_sub_eq' hdiff
  -- 1. Divergence of `K` term: `∑ a, weight a * mvfderiv (g(K, X a)) (b a) = 4`.
  have hdivK :
      ∑ a : Fin 4, BelRobinson.weight a *
        mvfderiv I₀ (g.toPseudoRiemannianMetric.pairField K (X a)) p (b a) = 4 := by
    have h1 :
        ∑ a : Fin 4, BelRobinson.weight a *
          mvfderiv I₀ (g.toPseudoRiemannianMetric.pairField K (X a)) p (b a) =
        ∑ a : Fin 4, BelRobinson.weight a * BelRobinson.weight a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hd_gKX, homotheticBivector_self, add_zero, hf]
      simp
    rw [h1]
    norm_num [Fin.sum_univ_four, BelRobinson.weight]
  -- 2. Directional derivative along `K`: `R(b r, b s)(K p) ⊥ K p` eliminates the curvature terms!
  have hK_sum : ∑ a : Fin 4, (BelRobinson.weight a * g.form p (K p) (b a)) • b a = K p := by
    obtain ⟨hK_eq, _⟩ := vec_decomp_signed_basis g b hf (K p)
    conv_rhs => rw [hK_eq]
    simp only [Fin.sum_univ_four, BelRobinson.weight, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    norm_num
  have hT0_K :
      ∑ a : Fin 4, BelRobinson.weight a * g.form p (K p) (b a) *
        mvfderiv I₀ (fun q => maxwellStress g q (hbiv q) (K q) (X 0 q)) p (b a) =
      maxwellStress g p (hbiv p) (K p) (b 0) +
        maxwellStress g p (hbiv p)
          (∑ c : Fin 4, (BelRobinson.weight c * hbiv p (K p) (b c)) • b c) (b 0) := by
    have hlin :
        ∑ a : Fin 4, BelRobinson.weight a * g.form p (K p) (b a) *
          mvfderiv I₀ (fun q => maxwellStress g q (hbiv q) (K q) (X 0 q)) p (b a) =
        mvfderiv I₀ (fun q => maxwellStress g q (hbiv q) (K q) (X 0 q)) p (K p) := by
      conv_rhs => rw [← hK_sum]
      simp only [map_sum, map_smul, smul_eq_mul, mul_assoc]
    rw [hlin]
    have hjetK := (maxwellStress_homothetic_firstJet g D hc ht hs hW hK hp b hf
      hΩ hpΩ X hXΩ hXp zX K (X 0) hKΩ (hXΩ 0) (K p)).2
    rw [hjetK, zX 0, hXp 0, zero_apply]
    have hT_zero_right : maxwellStress g p (hbiv p) (K p) 0 = 0 := by
      dsimp [maxwellStress]
      rw [single_contraction_in_signed_basis g b hf (hbiv p) (K p) 0]
      simp
    have hR_KK (r s : Fin 4) :
        g.form p (curvatureTensor D hs ht p (b r) (b s) (K p)) (K p) = 0 := by
      have hsk := curvatureTensor_metric_skew g.toPseudoRiemannianMetric D hc hs ht p
        (b r) (b s) (K p) (K p)
      linarith
    change maxwellStress g p (hbiv p) (D K p (K p)) (b 0) + maxwellStress g p (hbiv p) (K p) 0 +
      (∑ i : Fin 4, BelRobinson.weight i *
        ((∑ r : Fin 4, BelRobinson.weight r * g.form p (K p) (b r) *
            g.form p (curvatureTensor D hs ht p (b r) (b i) (K p)) (K p)) * hbiv p (b 0) (b i) +
          hbiv p (K p) (b i) *
          (∑ r : Fin 4, BelRobinson.weight r * g.form p (b 0) (b r) *
            g.form p (curvatureTensor D hs ht p (b r) (b i) (K p)) (K p)))) -
      (1 / 2 : ℝ) * g.form p (K p) (b 0) *
        (∑ r : Fin 4, ∑ s : Fin 4, BelRobinson.weight r * BelRobinson.weight s *
          hbiv p (b r) (b s) *
          g.form p (curvatureTensor D hs ht p (b r) (b s) (K p)) (K p)) = _
    rw [hT_zero_right, add_zero]
    simp_rw [hR_KK]
    simp only [mul_zero, zero_mul, add_zero, sub_zero, Finset.sum_const_zero]
    rw [hDK_vec (K p)]
    dsimp only [maxwellStress]
    simp_rw [single_contraction_in_signed_basis g b hf (hbiv p)]
    simp only [map_add, add_apply]
    have hsum_split :
        (∑ i : Fin 4, BelRobinson.weight i *
          (hbiv p (K p) (b i) +
            hbiv p (∑ c : Fin 4, (BelRobinson.weight c * hbiv p (K p) (b c)) • b c) (b i)) *
          hbiv p (b 0) (b i)) =
        (∑ i : Fin 4, BelRobinson.weight i * hbiv p (K p) (b i) * hbiv p (b 0) (b i)) +
        (∑ i : Fin 4, BelRobinson.weight i *
          hbiv p (∑ c : Fin 4, (BelRobinson.weight c * hbiv p (K p) (b c)) • b c) (b i) *
          hbiv p (b 0) (b i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_split]
    ring
  -- 3. Divergence of `T[ω](K, ·)` vanishes by `PolarizedMaxwell.sourceLaw`, trace-freeness, and skew×sym = 0.
  let e_wt : Fin 4 → ℝ := BelRobinson.weight
  let F_mat : Fin 4 → Fin 4 → ℝ := fun r s => hbiv p (b r) (b s)
  let H_mat : Fin 4 → Fin 4 → Fin 4 → ℝ := fun t r s =>
    g.form p (curvatureTensor D hs ht p (b r) (b s) (b t)) (K p)
  have hF_alt (r s : Fin 4) : F_mat r s = -F_mat s r :=
    homotheticBivector_skew g.toPseudoRiemannianMetric D K p (b r) (b s)
  have hH_alt (t r s : Fin 4) : H_mat t r s = -H_mat t s r := by
    dsimp [H_mat]
    have hsk : curvatureTensor D hs ht p (b r) (b s) (b t) =
        -curvatureTensor D hs ht p (b s) (b r) (b t) :=
      curvature_skew D (extend E (b r)) (extend E (b s)) (extend E (b t)) p
    rw [hsk, map_neg, neg_apply]
  have hH_closed (t r s : Fin 4) : H_mat t r s + H_mat r s t + H_mat s t r = 0 := by
    dsimp [H_mat]
    have hb := congrArg (fun w => g.form p w (K p))
      (curvatureTensor_bianchi D hs ht p (b r) (b s) (b t))
    rw [map_add, map_add, add_apply, add_apply, map_zero, zero_apply] at hb
    linarith
  have hH_source (i : Fin 4) : PolarizedMaxwell.source e_wt H_mat i = 0 := by
    unfold PolarizedMaxwell.source
    dsimp [e_wt, H_mat]
    have htr := trace_loweredRiemann g.toPseudoRiemannianMetric D hs ht hc p (b i) (K p)
    rw [hvac p hp, zero_apply, zero_apply, neg_zero] at htr
    let R_up := (g.toPseudoRiemannianMetric.musical p).symm.toLinearMap
    have hRcoord (a : Fin 4) : R_up (b.coord a) = BelRobinson.weight a • b a :=
      BelRobinson.metric_raise_coord g b hf a
    let B_lin : TangentSpace I₀ p →ₗ[ℝ] TangentSpace I₀ p →ₗ[ℝ] ℝ :=
      { toFun := fun u =>
          { toFun := fun v => (loweredRiemann g.toPseudoRiemannianMetric D hs ht p).eval u (b i) v (K p)
            map_add' := fun v₁ v₂ => by
              simpa only [CovariantFour.eval_slot2] using
                map_add ((loweredRiemann g.toPseudoRiemannianMetric D hs ht p).toLinearMap ![u, b i, 0, K p] 2) v₁ v₂
            map_smul' := fun c v => by
              simpa only [CovariantFour.eval_slot2, smul_eq_mul, RingHom.id_apply] using
                map_smul ((loweredRiemann g.toPseudoRiemannianMetric D hs ht p).toLinearMap ![u, b i, 0, K p] 2) c v }
        map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
          simpa only [CovariantFour.eval_slot0, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply] using
            map_add ((loweredRiemann g.toPseudoRiemannianMetric D hs ht p).toLinearMap ![0, b i, v, K p] 0) u₁ u₂
        map_smul' := fun c u => LinearMap.ext fun v => by
          simpa only [CovariantFour.eval_slot0, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            smul_eq_mul, RingHom.id_apply] using
            map_smul ((loweredRiemann g.toPseudoRiemannianMetric D hs ht p).toLinearMap ![0, b i, v, K p] 0) c u }
    have htrB := trace_contraction_in_basis b R_up B_lin
    change traceContraction R_up (fun u v => B_lin u v) = 0 at htr
    rw [htrB] at htr
    have hbt (a : Fin 4) :
        B_lin (b a) (R_up (b.coord a)) =
          BelRobinson.weight a * g.form p (curvatureTensor D hs ht p (b a) (b i) (b a)) (K p) := by
      rw [hRcoord a, map_smul]; rfl
    simpa only [hbt] using htr
  have hTa_div :
      ∑ a : Fin 4, BelRobinson.weight a *
        mvfderiv I₀ (fun q => maxwellStress g q (hbiv q) (K q) (X a q)) p (b a) = 0 := by
    have hexpand (a : Fin 4) :
        mvfderiv I₀ (fun q => maxwellStress g q (hbiv q) (K q) (X a q)) p (b a) =
          maxwellStress g p (hbiv p) (D K p (b a)) (b a) +
          ∑ m : Fin 4, BelRobinson.weight m * g.form p (K p) (b m) *
            ((1 / 2 : ℝ) * PolarizedMaxwell.stressRate e_wt F_mat F_mat H_mat H_mat a m a) := by
      have hj := (hjet_Ta a).2
      rw [hj, zX a, hXp a, zero_apply]
      have hT0 : maxwellStress g p (hbiv p) (K p) 0 = 0 := by
        dsimp [maxwellStress]
        rw [single_contraction_in_signed_basis g b hf (hbiv p) (K p) 0]
        simp
      rw [hT0, add_zero]
      have hK_ω (i : Fin 4) :
          hbiv p (K p) (b i) = ∑ m : Fin 4, BelRobinson.weight m * g.form p (K p) (b m) * F_mat m i := by
        conv_lhs => rw [← hK_sum]
        simp only [Fin.sum_univ_four, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          F_mat, mul_assoc]
      have hK_g :
          g.form p (K p) (b a) =
            ∑ m : Fin 4, BelRobinson.weight m * g.form p (K p) (b m) * (if m = a then e_wt m else 0) := by
        rw [Finset.sum_eq_single a]
        · have hw_sq : BelRobinson.weight a * e_wt a = 1 := by
            fin_cases a <;> norm_num [BelRobinson.weight, e_wt]
          simp only [↓reduceIte]
          linear_combination (norm := ring) g.form p (K p) (b a) * hw_sq.symm
        · intro m _ hma; simp [hma]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      have hsum_ba (i : Fin 4) :
          (∑ r : Fin 4, BelRobinson.weight r * g.form p (b a) (b r) * H_mat a r i) =
            H_mat a a i := by
        rw [Finset.sum_eq_single a]
        · have hw_sq : BelRobinson.weight a * BelRobinson.weight a = 1 := by
            fin_cases a <;> norm_num [BelRobinson.weight]
          rw [hf a a]
          simp only [↓reduceIte]
          linear_combination (norm := ring) H_mat a a i * hw_sq
        · intro r _ hra; rw [hf a r]; simp [Ne.symm hra]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      change maxwellStress g p (hbiv p) (D K p (b a)) (b a) +
        (∑ i : Fin 4, BelRobinson.weight i *
          ((∑ r : Fin 4, BelRobinson.weight r * g.form p (K p) (b r) * H_mat a r i) * F_mat a i +
            hbiv p (K p) (b i) *
              (∑ r : Fin 4, BelRobinson.weight r * g.form p (b a) (b r) * H_mat a r i))) -
        (1 / 2 : ℝ) * g.form p (K p) (b a) *
          (∑ r : Fin 4, ∑ s : Fin 4, BelRobinson.weight r * BelRobinson.weight s * F_mat r s * H_mat a r s) = _
      simp_rw [hsum_ba, hK_ω]
      rw [hK_g]
      have hcurv_eq :
          (∑ i : Fin 4, BelRobinson.weight i *
            ((∑ m : Fin 4, BelRobinson.weight m * g.form p (K p) (b m) * H_mat a m i) * F_mat a i +
              (∑ m : Fin 4, BelRobinson.weight m * g.form p (K p) (b m) * F_mat m i) * H_mat a a i)) -
          (1 / 2 : ℝ) *
            (∑ m : Fin 4, BelRobinson.weight m * g.form p (K p) (b m) * (if m = a then e_wt m else 0)) *
            (∑ r : Fin 4, ∑ s : Fin 4, BelRobinson.weight r * BelRobinson.weight s * F_mat r s * H_mat a r s) =
          ∑ m : Fin 4, BelRobinson.weight m * g.form p (K p) (b m) *
            ((1 / 2 : ℝ) * PolarizedMaxwell.stressRate e_wt F_mat F_mat H_mat H_mat a m a) := by
        have hq1 :
            (∑ i : Fin 4, BelRobinson.weight i *
              ((∑ m : Fin 4, BelRobinson.weight m * g.form p (K p) (b m) * H_mat a m i) * F_mat a i +
                (∑ m : Fin 4, BelRobinson.weight m * g.form p (K p) (b m) * F_mat m i) * H_mat a a i)) =
            ∑ m : Fin 4, BelRobinson.weight m * g.form p (K p) (b m) *
              (∑ i : Fin 4, e_wt i * (H_mat a m i * F_mat a i + F_mat m i * H_mat a a i)) := by
          trans (∑ i : Fin 4, ∑ m : Fin 4, BelRobinson.weight m * g.form p (K p) (b m) *
            (e_wt i * (H_mat a m i * F_mat a i + F_mat m i * H_mat a a i)))
          · refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [e_wt]
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
        rw [hq1]
        have hq2 :
            (1 / 2 : ℝ) *
              (∑ m : Fin 4, BelRobinson.weight m * g.form p (K p) (b m) * (if m = a then e_wt m else 0)) *
              (∑ r : Fin 4, ∑ s : Fin 4, BelRobinson.weight r * BelRobinson.weight s * F_mat r s * H_mat a r s) =
            ∑ m : Fin 4, BelRobinson.weight m * g.form p (K p) (b m) *
              ((1 / 2 : ℝ) * (if m = a then e_wt m else 0) *
                (∑ r : Fin 4, ∑ s : Fin 4, e_wt r * e_wt s * F_mat r s * H_mat a r s)) := by
          dsimp [e_wt]
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [hq2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold PolarizedMaxwell.stressRate
        have h2sum :
            (∑ i : Fin 4, e_wt i * (H_mat a m i * F_mat a i + F_mat m i * H_mat a a i)) =
            (1 / 2 : ℝ) * ∑ i : Fin 4, e_wt i *
              (H_mat a m i * F_mat a i + F_mat m i * H_mat a a i +
                H_mat a m i * F_mat a i + F_mat m i * H_mat a a i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have h2norm :
            (1 / 2 : ℝ) * (if m = a then e_wt m else 0) *
              (∑ r : Fin 4, ∑ s : Fin 4, e_wt r * e_wt s * F_mat r s * H_mat a r s) =
            (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (if m = a then e_wt m else 0) *
              (∑ r : Fin 4, ∑ s : Fin 4, e_wt r * e_wt s *
                (H_mat a r s * F_mat r s + F_mat r s * H_mat a r s))) := by
          have hdouble :
              (∑ r : Fin 4, ∑ s : Fin 4, e_wt r * e_wt s *
                (H_mat a r s * F_mat r s + F_mat r s * H_mat a r s)) =
              2 * (∑ r : Fin 4, ∑ s : Fin 4, e_wt r * e_wt s * F_mat r s * H_mat a r s) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
          rw [hdouble]
          ring
        rw [h2sum, h2norm]
        ring
      linarith [hcurv_eq]
    simp_rw [hexpand]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hfirst_zero :
        ∑ a : Fin 4, BelRobinson.weight a * maxwellStress g p (hbiv p) (D K p (b a)) (b a) = 0 := by
      have hlin_T (a : Fin 4) :
          maxwellStress g p (hbiv p) (D K p (b a)) (b a) =
            maxwellStress g p (hbiv p) (b a) (b a) +
              ∑ c : Fin 4, BelRobinson.weight c * hbiv p (b a) (b c) *
                maxwellStress g p (hbiv p) (b c) (b a) := by
        rw [hDK_vec (b a)]
        dsimp only [maxwellStress]
        simp_rw [single_contraction_in_signed_basis g b hf (hbiv p)]
        simp only [Fin.sum_univ_four, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        ring
      simp_rw [hlin_T, mul_add, Finset.sum_add_distrib]
      rw [maxwellStress_trace_signed_basis g b hf (hbiv p), zero_add]
      have hT_sym (u v : TangentSpace I₀ p) :
          maxwellStress g p (hbiv p) u v = maxwellStress g p (hbiv p) v u := by
        dsimp only [maxwellStress]
        rw [single_contraction_in_signed_basis g b hf (hbiv p) u v,
          single_contraction_in_signed_basis g b hf (hbiv p) v u, g.symmetric p u v]
        simp only [Fin.sum_univ_four]
        ring
      have hskew_sum :
          (∑ a : Fin 4, BelRobinson.weight a *
            ∑ c : Fin 4, BelRobinson.weight c * hbiv p (b a) (b c) *
              maxwellStress g p (hbiv p) (b c) (b a)) = 0 := by
        have hsw :
            (∑ a : Fin 4, BelRobinson.weight a *
              ∑ c : Fin 4, BelRobinson.weight c * hbiv p (b a) (b c) *
                maxwellStress g p (hbiv p) (b c) (b a)) =
            -(∑ a : Fin 4, BelRobinson.weight a *
              ∑ c : Fin 4, BelRobinson.weight c * hbiv p (b a) (b c) *
                maxwellStress g p (hbiv p) (b c) (b a)) := by
          have hlhs :
              (∑ a : Fin 4, BelRobinson.weight a *
                ∑ c : Fin 4, BelRobinson.weight c * hbiv p (b a) (b c) *
                  maxwellStress g p (hbiv p) (b c) (b a)) =
              ∑ a : Fin 4, ∑ c : Fin 4, BelRobinson.weight c *
                (BelRobinson.weight a * hbiv p (b c) (b a) *
                  maxwellStress g p (hbiv p) (b a) (b c)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
          conv_lhs => rw [hlhs]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [homotheticBivector_skew g.toPseudoRiemannianMetric D K p (b c) (b a),
            hT_sym (b a) (b c)]
          ring
        linarith
      exact hskew_sum
    have hsecond_zero :
        (∑ a : Fin 4, BelRobinson.weight a *
          ∑ m : Fin 4, BelRobinson.weight m * g.form p (K p) (b m) *
            ((1 / 2 : ℝ) * PolarizedMaxwell.stressRate e_wt F_mat F_mat H_mat H_mat a m a)) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hsym_rate (a : Fin 4) :
          PolarizedMaxwell.stressRate e_wt F_mat F_mat H_mat H_mat a m a =
            PolarizedMaxwell.stressRate e_wt F_mat F_mat H_mat H_mat a a m := by
        unfold PolarizedMaxwell.stressRate
        by_cases hma : m = a
        · subst hma; rfl
        · have ham : a ≠ m := Ne.symm hma
          simp only [hma, ham, ↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      have hpull :
          (∑ a : Fin 4, BelRobinson.weight a *
            (BelRobinson.weight m * g.form p (K p) (b m) *
              ((1 / 2 : ℝ) * PolarizedMaxwell.stressRate e_wt F_mat F_mat H_mat H_mat a m a))) =
          ((1 / 2 : ℝ) * BelRobinson.weight m * g.form p (K p) (b m)) *
            ∑ a : Fin 4, e_wt a * PolarizedMaxwell.stressRate e_wt F_mat F_mat H_mat H_mat a a m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hsym_rate a]; dsimp [e_wt]; ring
      rw [hpull, PolarizedMaxwell.contract_stressRate e_wt
        (fun i => by fin_cases i <;> norm_num [e_wt, BelRobinson.weight]) F_mat F_mat H_mat H_mat m,
        PolarizedMaxwell.sourceLaw e_wt F_mat F_mat H_mat H_mat
          hF_alt hF_alt hH_alt hH_alt hH_closed hH_closed m]
      simp_rw [hH_source, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, mul_zero]
    rw [hfirst_zero, hsecond_zero, add_zero]
  -- 4. Last term `- ∑ a, weight a * T[ω](K, b a) * mvfderiv (g(K, X 0)) (b a)`.
  have hlast :
      ∑ a : Fin 4, BelRobinson.weight a *
        (maxwellStress g p (hbiv p) (K p) (b a) *
          mvfderiv I₀ (g.toPseudoRiemannianMetric.pairField K (X 0)) p (b a)) =
      maxwellStress g p (hbiv p) (K p) (b 0) +
        ∑ a : Fin 4, BelRobinson.weight a * maxwellStress g p (hbiv p) (K p) (b a) *
          hbiv p (b a) (b 0) := by
    simp_rw [hd_gKX, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single 0]
      · simp [hf, BelRobinson.weight]
      · intro a _ ha0; simp [hf, ha0]
      · intro h0; exact (h0 (Finset.mem_univ 0)).elim
    · refine Finset.sum_congr rfl fun a _ => by ring
  -- Assemble all four pieces!
  have hT_sym0 : maxwellStress g p (hbiv p) (K p) (b 0) = maxwellStress g p (hbiv p) (b 0) (K p) := by
    dsimp only [maxwellStress]
    rw [single_contraction_in_signed_basis g b hf (hbiv p) (K p) (b 0),
      single_contraction_in_signed_basis g b hf (hbiv p) (b 0) (K p),
      g.symmetric p (K p) (b 0)]
    simp only [Fin.sum_univ_four]
    ring
  have hcomm := maxwellStress_contraction_commutator_signed_basis g b hf (hbiv p)
    (homotheticBivector_skew g.toPseudoRiemannianMetric D K p) (K p) (b 0)
  have hsplit_all :
      (∑ a : Fin 4, BelRobinson.weight a *
        (mvfderiv I₀ (g.toPseudoRiemannianMetric.pairField K (X a)) p (b a) *
          maxwellStress g p (hbiv p) (K p) (b 0) +
        g.form p (K p) (b a) *
          mvfderiv I₀ (fun q => maxwellStress g q (hbiv q) (K q) (X 0 q)) p (b a) -
        (mvfderiv I₀ (fun q => maxwellStress g q (hbiv q) (K q) (X a q)) p (b a) *
          g.form p (K p) (b 0) +
        maxwellStress g p (hbiv p) (K p) (b a) *
          mvfderiv I₀ (g.toPseudoRiemannianMetric.pairField K (X 0)) p (b a)))) =
      (∑ a : Fin 4, BelRobinson.weight a *
        mvfderiv I₀ (g.toPseudoRiemannianMetric.pairField K (X a)) p (b a)) *
          maxwellStress g p (hbiv p) (K p) (b 0) +
      (∑ a : Fin 4, BelRobinson.weight a * g.form p (K p) (b a) *
        mvfderiv I₀ (fun q => maxwellStress g q (hbiv q) (K q) (X 0 q)) p (b a)) -
      (∑ a : Fin 4, BelRobinson.weight a *
        mvfderiv I₀ (fun q => maxwellStress g q (hbiv q) (K q) (X a q)) p (b a)) *
          g.form p (K p) (b 0) -
      (∑ a : Fin 4, BelRobinson.weight a *
        (maxwellStress g p (hbiv p) (K p) (b a) *
          mvfderiv I₀ (g.toPseudoRiemannianMetric.pairField K (X 0)) p (b a))) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hsplit_all, hdivK, hT0_K, hTa_div, zero_mul, sub_zero, hlast, hT_sym0]
  linarith

end TransgressionRate

end TruthMines.Results.UntwistedSelfSimilarFillIn
end
