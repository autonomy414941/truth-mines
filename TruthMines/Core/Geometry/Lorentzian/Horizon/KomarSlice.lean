module

public import TruthMines.Core.Geometry.Lorentzian.Horizon.KomarLocal
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.ConstraintTrace
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.ConnectionSplit
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.MeanCurvature
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Expansion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Tactic.Abel

/-! # Native Komar flux on a spacelike hypersurface

The flux covector pairs the actual antisymmetric Komar tensor with the
chosen genuine unit normal. Its raised vector is smooth. The Gauss and
Weingarten connection equations show that the induced divergence is the
negative ambient Ricci source; the symmetric second-form contribution
cancels against the antisymmetric Komar tensor.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle Finset IsManifold
open scoped ContDiff Manifold Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking
open CurvatureOperator
variable {X E S M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,E) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField Iₘ M
local notation "Conn" => CovariantDerivative Iₘ E (TangentSpace Iₘ : M → Type _)
local notation "ConnS" => CovariantDerivative Iₛ X (TangentSpace Iₛ : S → Type _)
variable (m : SpacelikeMarking G X S) (D : Conn)

/-- The actual flux covector `v ↦ F(di(v),n)` on the genuine marked slice. -/
def komarFluxCovector (m : SpacelikeMarking G X S) (D : Conn) (K : Fld) (s : S) : TangentSpace Iₛ s →L[ℝ] ℝ :=
  ((komarBilin G.toPseudoRiemannianMetric D K (m.map s)).flip (m.normal s)).comp (mfderiv Iₛ Iₘ m.map s)

/-- The actual vector field obtained by raising the flux with the induced
positive metric, rather than choosing a coordinate representative. -/
def komarFluxVector (m : SpacelikeMarking G X S) (D : Conn) (K : Fld) (s : S) : TangentSpace Iₛ s :=
  (m.inducedMetric.form s).inverse (m.komarFluxCovector D K s)

theorem komarFluxVector_pair (m : SpacelikeMarking G X S) (D : Conn) (K : Fld) (s : S) (v : TangentSpace Iₛ s) :
    m.inducedMetric.form s (m.komarFluxVector D K s) v =
      komarBilin G.toPseudoRiemannianMetric D K (m.map s) (mfderiv Iₛ Iₘ m.map s v) (m.normal s) := by
  exact congrArg (fun L : TangentSpace Iₛ s →L[ℝ] ℝ => L v)
    ((m.inducedMetric.form_isInvertible s).self_apply_inverse (m.komarFluxCovector D K s))

variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
  (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U)

/-- The coordinate covector of the genuine flux is smooth. This is proved
from the true tangent map of the embedding and the smooth ambient normal
and Killing derivative, using arbitrary genuine chart directions. -/
private theorem komarFluxCovector_smooth_coords (m : SpacelikeMarking G X S) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
      (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U) (K : Fld)
    (hK : ContMDiff Iₘ (Iₘ).tangent ∞ (T% K)) (s : S) :
    ContMDiffAt Iₛ 𝓘(ℝ,X →L[ℝ] ℝ) ∞
      (fun q => ContinuousLinearMap.inCoordinates X (TangentSpace Iₛ) ℝ (fun _ : S => ℝ)
        s q s q (m.komarFluxCovector D K q)) s := by
  let c := chartAt X s
  have hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S := chart_mem_maximalAtlas s
  have hcs := mem_chart_source X s
  let t := trivializationAt X (TangentSpace Iₛ) s
  let C := fun q => ContinuousLinearMap.inCoordinates X (TangentSpace Iₛ) ℝ (fun _ : S => ℝ)
    s q s q (m.komarFluxCovector D K q)
  have hcoord (q : S) (hq : q ∈ c.source) (v : X) :
      C q v = m.komarFluxCovector D K q (AtlasChart.field c v q) := by
    have ht : q ∈ t.baseSet := by simpa [t,TangentBundle.trivializationAt_baseSet] using hq
    have hs' : t.symmL ℝ q v = AtlasChart.field c v q := by
      rw [TangentBundle.symmL_trivializationAt hq]
      change mfderivWithin Iₛ Iₛ c.symm (range Iₛ) (c q) v = _
      rw [show range Iₛ = univ by simp,mfderivWithin_univ,
        ← AtlasChart.field_eq_inverse_derivative c hc (c.map_source hq) v,c.left_inv hq]
    unfold C ContinuousLinearMap.inCoordinates
    simp only [ContinuousLinearMap.comp_apply,Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization,ContinuousLinearMap.id_apply]
    change m.komarFluxCovector D K q (t.symmL ℝ q v) = _
    rw [hs']
  have hf (q : S) (hq : q ∈ c.source) (v : X) :
      ContMDiffAt Iₛ 𝓘(ℝ,ℝ) ∞ (fun r => m.komarFluxCovector D K r (AtlasChart.field c v r)) q := by
    have hpush : ContMDiffAt Iₛ (Iₘ).tangent ∞
        (fun r => TotalSpace.mk' E (m.map r) (mfderiv Iₛ Iₘ m.map r (AtlasChart.field c v r))) q :=
      (m.embedded.contMDiff.contMDiffAt.contMDiffAt_tangentMap (by simp)).comp q
        (AtlasChart.field_smooth c hc v hq)
    have hd := (hs Set.univ isOpen_univ).contMDiff (σ := K) hK.contMDiffOn
    have hd' := ((hd (m.map q) trivial).contMDiffAt Filter.univ_mem).comp q m.embedded.contMDiff.contMDiffAt
    have hDK := hd'.clm_bundle_apply hpush
    have hg := (G.toPseudoRiemannianMetric.smooth_form (m.map q)).comp q m.embedded.contMDiff.contMDiffAt
    have hv := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ) hDK (m.smoothNormal q)
    exact (contMDiffAt_totalSpace.mp hv).2
  have hCD : ContDiffOn ℝ ∞ (fun y => C (c.symm y)) c.target := by
    apply contDiffOn_clm_apply.mpr
    intro v y hy
    have hh := ((hf (c.symm y) (c.map_target hy) v).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt
    exact (hh.congr_of_eventuallyEq (by
      filter_upwards [c.open_target.mem_nhds hy] with z hz
      exact hcoord (c.symm z) (c.map_target hz) v)).contDiffWithinAt
  have hfin := ((hCD.contDiffAt (c.open_target.mem_nhds (c.map_source hcs))).contMDiffAt).comp s
    (contMDiffAt_of_mem_maximalAtlas hc hcs)
  exact hfin.congr_of_eventuallyEq (by
    filter_upwards [c.open_source.mem_nhds hcs] with q hq
    exact congrArg C (c.left_inv hq).symm)

/-- Raising the smooth flux gives a genuine smooth tangent vector field. -/
theorem komarFluxVector_smooth (m : SpacelikeMarking G X S) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
      (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U) (K : Fld) (hK : ContMDiff Iₘ (Iₘ).tangent ∞ (T% K)) :
    ContMDiff Iₛ (Iₛ).tangent ∞ (T% (m.komarFluxVector D K)) := by
  intro s
  rw [Bundle.contMDiffAt_section]
  let h := m.inducedMetric
  let t := trivializationAt X (TangentSpace Iₛ) s
  let B := fun q => ContinuousLinearMap.inCoordinates X (TangentSpace Iₛ) (X →L[ℝ] ℝ)
    (fun r : S => TangentSpace Iₛ r →L[ℝ] ℝ) s q s q (h.form q)
  let C := fun q => ContinuousLinearMap.inCoordinates X (TangentSpace Iₛ) ℝ (fun _ : S => ℝ)
    s q s q (m.komarFluxCovector D K q)
  have hB : ContMDiffAt Iₛ 𝓘(ℝ,X →L[ℝ] X →L[ℝ] ℝ) ∞ B s :=
    ((contMDiffAt_hom_bundle _).mp (h.smooth_form s)).2
  have hC := m.komarFluxCovector_smooth_coords D hs K hK s
  have base := mem_baseSet_trivializationAt X (TangentSpace Iₛ) s
  have invertible (q : S) (hq : q ∈ t.baseSet) : (B q).IsInvertible := by
    let J := t.continuousLinearEquivAt ℝ q hq
    let L := (ContinuousLinearEquiv.arrowCongr J (ContinuousLinearEquiv.refl ℝ ℝ))
    have e : B q = L.toContinuousLinearMap.comp ((h.form q).comp J.symm.toContinuousLinearMap) := by
      ext a b
      rw [inCoordinates_apply_eq₂ hq hq (show q ∈ (trivializationAt ℝ (fun _ : S => ℝ) s).baseSet from trivial)]
      simp [J,L,Trivialization.symm_continuousLinearEquivAt_eq']
      rw [Trivialization.symmL_apply (R := ℝ) t hq]
    rw [e]
    exact ContinuousLinearMap.isInvertible_equiv.comp ((h.form_isInvertible q).comp ContinuousLinearMap.isInvertible_equiv)
  have hinv : ContMDiffAt Iₛ 𝓘(ℝ,(X →L[ℝ] ℝ) →L[ℝ] X) ∞ (fun q => (B q).inverse) s :=
    ((invertible s base).contDiffAt_map_inverse.contMDiffAt).comp s hB
  refine (hinv.clm_apply hC).congr_of_eventuallyEq ?_
  filter_upwards [t.open_baseSet.mem_nhds base] with q hq
  let J := t.continuousLinearEquivAt ℝ q hq
  change J (m.komarFluxVector D K q) = (B q).inverse (C q)
  apply (invertible q hq).injective
  rw [(invertible q hq).self_apply_inverse]
  ext v
  unfold B C
  rw [inCoordinates_apply_eq₂ hq hq (show q ∈ (trivializationAt ℝ (fun _ : S => ℝ) s).baseSet from trivial)]
  simp [J,Trivialization.symm_continuousLinearEquivAt_eq',Trivialization.symmL_apply,komarFluxVector_pair]
  unfold ContinuousLinearMap.inCoordinates
  simp [komarFluxCovector]
  change h.form q (t.symm q (t ⟨q,m.komarFluxVector D K q⟩).2) (t.symm q v) =
    komarBilin G.toPseudoRiemannianMetric D K (m.map q) (mfderiv Iₛ Iₘ m.map q (t.symmL ℝ q v)) (m.normal q)
  rw [t.symm_apply_apply_mk hq,Trivialization.symmL_apply (R := ℝ) t hq]
  exact m.komarFluxVector_pair D K q (t.symm q v)



/-- A useful decomposition of an actual adapted tangent frame vector,
into the actual unit normal and a pushed-forward slice direction. -/
private theorem GaussianPatch.adaptedField_decomp {m : SpacelikeMarking G X S} {D : Conn} (A : GaussianPatch m D)
    (L : (ℝ × X) ≃L[ℝ] E) (s : S) (hA : s ∈ A.domain) (v : ℝ × X) :
    A.adaptedField L v (m.map s) = v.1 • m.normal s +
      mfderiv Iₛ Iₘ m.map s (AtlasChart.field A.u v.2 s) := by
  have hp := A.ambientChart_point L s hA
  rw [← A.normal_field_slice L s hA,← A.spatial_field_slice L s hA]
  let c := A.ambientChart L
  apply (AtlasChart.deriv_invertible c (A.ambientChart_atlas L) hp).injective
  rw [map_add,map_smul]
  change mfderiv Iₘ Iₘ c (m.map s) (AtlasChart.field c (L v) (m.map s)) =
    v.1 • (mfderiv Iₘ Iₘ c (m.map s) (AtlasChart.field c (L (1,0)) (m.map s))) +
      mfderiv Iₘ Iₘ c (m.map s) (AtlasChart.field c (L (0,v.2)) (m.map s))
  simp only [AtlasChart.push_field c (A.ambientChart_atlas L) _ hp]
  calc
    L v = L (v.1 • ((1 : ℝ), (0 : X)) + (0,v.2)) := congrArg L (by ext <;> simp)
    _ = _ := by rw [map_add,map_smul]

/-- Pointwise Komar divergence on the genuine spacelike marking. The only
connections used are genuine metric-compatible torsion-free connections
of the ambient metric and its true positive induced metric. This theorem
retains the Ricci source, even in non-Ricci-flat spacetimes. -/
theorem komarFlux_divergence (m : SpacelikeMarking G X S) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
      (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U) (L : (ℝ × X) ≃L[ℝ] E) (C : ConnS)
    (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (sc : m.inducedMetric.Compatible C) (st : C.torsion = 0)
    (K : Fld) (hK : ContMDiff Iₘ (Iₘ).tangent ∞ (T% K)) (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn K Set.univ)
    (s : S) : NullOptics.expansion C (m.komarFluxVector D K) s =
      -ricciTensor D hs ht (m.map s) (m.normal s) (K (m.map s)) := by
  classical
  let h := m.inducedMetric
  let p := m.map s
  let n := m.normal s
  let F := komarBilin G.toPseudoRiemannianMetric D K
  let Z := m.komarFluxVector D K
  let R := curvatureTensor D hs ht p
  obtain ⟨B,hB,hSym,h2,eqB⟩ := m.exists_nativeSecondForm L D hc ht
  obtain ⟨A,hA⟩ := m.exists_gaussianPatch L.toLinearEquiv.finrank_eq D hc ht s
  have hp := A.ambientChart_point L s hA
  have hZ : MDiffAt (T% Z) s := (m.komarFluxVector_smooth D hs K hK s).mdifferentiableAt (by simp)
  obtain ⟨b,hb⟩ := m.exists_induced_orthonormalBasis s
  let e := fun i => mfderiv Iₛ Iₘ m.map s (b i)
  let U := fun i => AtlasChart.field A.u (mfderiv Iₛ Iₛ A.u s (b i))
  let T := fun i => A.adaptedField L (0,mfderiv Iₛ Iₛ A.u s (b i))
  let N := A.adaptedField L (1,0)
  have uval (i : _) : U i s = b i := by
    apply (AtlasChart.deriv_invertible A.u A.u_atlas hA.1).injective
    exact AtlasChart.push_field A.u A.u_atlas _ hA.1
  have tval (i : _) : T i p = e i := by
    rw [show T i p = mfderiv Iₛ Iₘ m.map s (U i s) from A.spatial_field_slice L s hA _,uval]
  have nval : N p = n := A.normal_field_slice L s hA
  have uSmooth (i : _) : MDiffAt (T% (U i)) s :=
    (AtlasChart.field_smooth A.u A.u_atlas _ hA.1).mdifferentiableAt (by simp)
  have tSmooth (i : _) : MDiffAt (T% (T i)) p :=
    (A.adapted_smooth L _ hp _).mdifferentiableAt (by simp)
  have nSmooth : MDiffAt (T% N) p :=
    (A.adapted_smooth L _ hp _).mdifferentiableAt (by simp)
  have fsk (u v : TangentSpace Iₘ p) : F p u v = -F p v u :=
    komarBilin_skew G.toPseudoRiemannianMetric D hc ht K hK hk p u v
  have fnn : F p n n = 0 := by linarith only [fsk n n]
  have gauss (i j : _) : D (T j) p (e i) =
      (-B s (b i) (b j)) • n + mfderiv Iₛ Iₘ m.map s (C (U j) s (b i)) := by
    rw [← tval i,← A.productSymbol_field L p hp]
    rw [A.spatial_symbol_split L B C hc ht sc st h2 s hA]
    rw [A.adaptedField_decomp L s hA]
    change (-B s (U i s) (U j s)) • n + mfderiv Iₛ Iₘ m.map s
      (AtlasChart.field A.u (AtlasChart.connectionSymbol (Module.finBasis ℝ X) A.u C s
        (mfderiv Iₛ Iₛ A.u s (b j)) (mfderiv Iₛ Iₛ A.u s (b i))) s) = _
    rw [uval i,uval j]
    have uEq : AtlasChart.field A.u (AtlasChart.connectionSymbol (Module.finBasis ℝ X) A.u C s
        (mfderiv Iₛ Iₛ A.u s (b j)) (mfderiv Iₛ Iₛ A.u s (b i))) s = C (U j) s (b i) := by
      apply (AtlasChart.deriv_invertible A.u A.u_atlas hA.1).injective
      rw [AtlasChart.push_field A.u A.u_atlas _ hA.1,AtlasChart.connectionSymbol_apply (Module.finBasis ℝ X) A.u A.u_atlas C hA.1]
      change mfderiv Iₛ Iₛ A.u s (C (U j) s (U i s)) =
        mfderiv Iₛ Iₛ A.u s (C (U j) s (b i))
      rw [uval i]
    rw [uEq]
  have wein (i : _) : D N p (e i) = -mfderiv Iₛ Iₘ m.map s (m.shape B s (b i)) := by
    rw [←tval i,← A.productSymbol_field L p hp]
    rw [A.normal_symbol_split L B hc s hA (eqB A s hA)]
    rw [A.adaptedField_decomp L s hA]
    simp only [zero_smul,zero_add]
    change mfderiv Iₛ Iₘ m.map s (AtlasChart.field A.u
      (-mfderiv Iₛ Iₛ A.u s (m.shape B s (U i s))) s) = _
    rw [uval i]
    have hfield : AtlasChart.field A.u (-mfderiv Iₛ Iₛ A.u s (m.shape B s (b i))) s = -m.shape B s (b i) := by
      apply (AtlasChart.deriv_invertible A.u A.u_atlas hA.1).injective
      rw [AtlasChart.push_field A.u A.u_atlas _ hA.1,map_neg]
    rw [hfield,map_neg]
  have rate (i : _) : h.form s (C Z s (b i)) (b i) =
      G.toPseudoRiemannianMetric.form p (R (e i) (K p) (e i)) n -
        F p (e i) (mfderiv Iₛ Iₘ m.map s (m.shape B s (b i))) := by
    have ev : h.pairField Z (U i) =ᶠ[𝓝 s]
        (fun q => F q (T i q) (N q)) ∘ m.map := by
      filter_upwards [A.spatial_germ L s hA (mfderiv Iₛ Iₛ A.u s (b i)),A.normal_germ L s hA] with r ht' hn'
      change h.form r (Z r) (U i r) = F (m.map r) (T i (m.map r)) (N (m.map r))
      change T i (m.map r) = mfderiv Iₛ Iₘ m.map r (U i r) at ht'
      change N (m.map r) = m.normal r at hn'
      rw [ht',hn']
      exact m.komarFluxVector_pair D K r (U i r)
    have hF := komarBilin_differentiable G.toPseudoRiemannianMetric D hs K hK p
    have ch := mvfderiv_comp_apply s (hF (T i) N (tSmooth i) nSmooth)
      (m.embedded.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (b i)
    have ev' : mvfderiv Iₛ (h.pairField Z (U i)) s (b i) =
        mvfderiv Iₛ ((fun q => F q (T i q) (N q)) ∘ m.map) s (b i) :=
      DFunLike.congr_fun (ev.mfderiv_eq (I := Iₛ) (I' := 𝓘(ℝ,ℝ))) (b i)
    have ch' := ev'.trans ch
    have hp1 := sc s Z (U i) hZ (uSmooth i) (b i)
    change mvfderiv Iₛ (h.pairField Z (U i)) s (b i) =
      h.form s (C Z s (b i)) (U i s) + h.form s (C (U i) s (b i)) (Z s) at hp1
    rw [uval i,h.symmetric s (C (U i) s (b i)) (Z s),m.komarFluxVector_pair D K] at hp1
    have hcov := komarBilin_covariant G.toPseudoRiemannianMetric D hs hc ht K hK hk p (e i) (e i) n
    rw [← tval i,← nval,bilinearCovariantDerivative_apply D F p hF (T i) N (tSmooth i) nSmooth,
      tval i,nval,gauss i i,wein i] at hcov
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,fnn,mul_zero,zero_add,map_neg] at hcov
    change mvfderiv Iₛ (h.pairField Z (U i)) s (b i) =
      mvfderiv Iₘ (fun q => F q (T i q) (N q)) p (e i) at ch'
    linarith only [hcov,hp1,ch']
  let gf : TangentSpace Iₛ s →ₗ[ℝ] TangentSpace Iₛ s →ₗ[ℝ] ℝ :=
    { toFun := fun u => (h.form s u).toLinearMap
      map_add' := by intro u v; ext w; simp
      map_smul' := by intro a u; ext w; simp }
  have htr := trace_signedBasis gf b (fun _ => 1) (by simp) hb (C Z s).toLinearMap
  change NullOptics.expansion C Z s = ∑ i, (1:ℝ) * h.form s (C Z s (b i)) (b i) at htr
  simp only [one_mul] at htr
  have shapeRepr (i : _) : m.shape B s (b i) = ∑ j, B s (b i) (b j) • b j := by
    rw [← b.sum_repr (m.shape B s (b i))]
    -- Compare the coefficients of the genuine orthonormal tangent basis.
    apply Finset.sum_congr rfl
    intro j hj
    have he := repr_signedBasis gf b (fun _ => 1) (by simp) hb (m.shape B s (b i)) j
    change b.repr (m.shape B s (b i)) j = (1:ℝ) * h.form s (m.shape B s (b i)) (b j) at he
    rw [he,one_mul,m.shape_pair B]
  have vanish : ∑ i, F p (e i) (mfderiv Iₛ Iₘ m.map s (m.shape B s (b i))) = 0 := by
    have e₁ (i : _) : F p (e i) (mfderiv Iₛ Iₘ m.map s (m.shape B s (b i))) =
        ∑ j, B s (b i) (b j) * F p (e i) (e j) := by
      rw [shapeRepr i,map_sum,map_sum]
      simp only [map_smul,smul_eq_mul]
      rfl
    simp_rw [e₁]
    let S := ∑ i, ∑ j, B s (b i) (b j) * F p (e i) (e j)
    have eS : S = -S := by
      change _ = -∑ i, ∑ j, B s (b i) (b j) * F p (e i) (e j)
      rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hSym s (b j) (b i),fsk (e j) (e i)]
      ring
    linarith only [eS]
  have ric := A.ambientRicci_trace L hs ht s hA b hb n (K p)
  have hnn := curvatureTensor_metric_skew G.toPseudoRiemannianMetric D hc hs ht p n (K p) n n
  have hnzero : G.toPseudoRiemannianMetric.form p (R n (K p) n) n = 0 := by linarith only [hnn]
  rw [hnzero,neg_zero,zero_add] at ric
  have hsum : ∑ i, G.toPseudoRiemannianMetric.form p (R (e i) (K p) (e i)) n =
      - ∑ i, G.toPseudoRiemannianMetric.form p (R (e i) (K p) n) (e i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => curvatureTensor_metric_skew G.toPseudoRiemannianMetric D hc hs ht p (e i) (K p) (e i) n
  rw [htr]
  simp_rw [rate]
  rw [Finset.sum_sub_distrib,vanish,sub_zero,hsum,ric]

end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian
