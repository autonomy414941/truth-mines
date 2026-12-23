module

public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Riccati
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import TruthMines.Core.Geometry.Lorentzian.ScalarFirstJet

/-! # Trace of the covariant derivative of a tangent endomorphism
The derivative of the moving basis contributes a commutator, whose trace
is zero. No covariantly constant local frame is assumed.
-/
@[expose] public noncomputable section
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.NullOptics
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "Field" => PseudoRiemannianMetric.TangentField I M

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Finite-sum linearity of a covariant derivative at a point where every summand is
differentiable. -/
theorem connection_sum {ι : Type*}
    (D : CovariantDerivative I E (TangentSpace I : M → Type _)) (p : M)
    (s : ι → Field) (t : Finset ι) (hs : ∀ i ∈ t, MDiffAt (T% (s i)) p) :
    D (fun q => ∑ i ∈ t, s i q) p = ∑ i ∈ t, D (s i) p := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact D.isCovariantDerivativeOnUniv.zero
  | insert i t hi ih =>
    have hi_d : MDiffAt (T% (s i)) p := hs i (Finset.mem_insert_self i t)
    have ht_d : ∀ j ∈ t, MDiffAt (T% (s j)) p := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    have e : (fun q => ∑ j ∈ insert i t, s j q) = s i + (fun q => ∑ j ∈ t, s j q) := by
      funext q; simp [hi]
    rw [e, D.isCovariantDerivativeOnUniv.add hi_d
      (MDifferentiableAt.sum_section ht_d), ih ht_d, Finset.sum_insert hi]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Differentiate a section expressed in any moving differentiable frame;
the two summands are its scalar rate and the contribution of the frame.
Only the germ of the expansion is needed. -/
private theorem differentiate_coefficients {ι : Type*} [Fintype ι]
    (D : CovariantDerivative I E (TangentSpace I : M → Type _)) {p : M}
    (v : TangentSpace I p) (Y : Field) (s : ι → Field) (c : ι → M → ℝ)
    (hY : MDiffAt (T% Y) p) (hs : ∀ j, MDiffAt (T% (s j)) p)
    (hc : ∀ j, MDiffAt (c j) p)
    (he : Y =ᶠ[𝓝 p] fun q => ∑ i, c i q • s i q) :
    D Y p v = ∑ i, (c i p • D (s i) p v + mvfderiv I (c i) p v • s i p) := by
  classical
  let t (j : ι) : Field := c j • s j
  have ht (j : ι) : MDiffAt (T% (t j)) p := (hc j).smul_section (hs j)
  have hg : MDiffAt (T% (fun q => ∑ i, t i q)) p :=
    MDifferentiableAt.sum_section (s := Finset.univ) (fun j _ => ht j)
  have h := D.isCovariantDerivativeOn.congr_of_eventuallyEq hY hg Filter.univ_mem he
  rw [h, connection_sum D p t Finset.univ (fun j _ => ht j), sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change D (c i • s i) p v = _
  rw [D.isCovariantDerivativeOnUniv.leibniz (hs i) (hc i)]
  rfl

private theorem trace_conjugation_rate {V ι : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis ι ℝ V) (A Γ L : V →ₗ[ℝ] V) (dc : ι → ι → ℝ)
    (rate : ∀ j, L (b j) = (∑ i, dc i j • b i) + Γ (A (b j)) - A (Γ (b j))) :
    LinearMap.trace ℝ V L = ∑ j, dc j j := by
  let P := L + A * Γ - Γ * A
  have eq (j : ι) : P (b j) = ∑ i, dc i j • b i := by
    change L (b j) + A (Γ (b j)) - Γ (A (b j)) = _
    rw [rate]; abel
  have htr : LinearMap.trace ℝ V P = LinearMap.trace ℝ V L := by
    simp [P, LinearMap.trace_mul_comm ℝ A Γ]
  rw [← htr, LinearMap.trace_eq_matrix_trace ℝ b]
  simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, eq, Finsupp.single_apply]

omit [CompleteSpace E] in
/-- Differentiation commutes with trace in a moving frame. The coefficient
and frame identities are only local; no derivatives of the frame are assumed
to vanish at the point. -/
private theorem trace_rate_of_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : CovariantDerivative I E (TangentSpace I : M → Type _)) {p : M}
    (v : TangentSpace I p) (A : (q : M) → TangentSpace I q →L[ℝ] TangentSpace I q)
    (L : TangentSpace I p →ₗ[ℝ] TangentSpace I p)
    (b : Module.Basis ι ℝ (TangentSpace I p)) (s : ι → Field) (c : ι → ι → M → ℝ)
    (hb : ∀ j, s j p = b j) (hs : ∀ j, MDiffAt (T% (s j)) p)
    (hA : ∀ j, MDiffAt (T% (fun q => A q (s j q))) p)
    (hc : ∀ i j, MDiffAt (c i j) p)
    (he : ∀ j, (fun q => A q (s j q)) =ᶠ[𝓝 p] fun q => ∑ i, c i j q • s i q)
    (htr : (fun q => LinearMap.trace ℝ (TangentSpace I q) (A q).toLinearMap)
        =ᶠ[𝓝 p] (∑ i, c i i))
    (hL : ∀ j, L (s j p) = D (fun q => A q (s j q)) p v - A p (D (s j) p v)) :
    MDiffAt (fun q => LinearMap.trace ℝ (TangentSpace I q) (A q).toLinearMap) p ∧
    mvfderiv I (fun q => LinearMap.trace ℝ (TangentSpace I q) (A q).toLinearMap) p v =
      LinearMap.trace ℝ (TangentSpace I p) L := by
  classical
  let Γ := b.constr ℝ (fun j => D (s j) p v)
  have hΓ (j : ι) : Γ (b j) = D (s j) p v := by simp [Γ]
  let dc' := fun i j => mvfderiv I (c i j) p v
  have rate (j : ι) :
      L (b j) = (∑ i, dc' i j • b i) + Γ ((A p).toLinearMap (b j)) -
        (A p).toLinearMap (Γ (b j)) := by
    have hj : A p (s j p) = ∑ i, c i j p • s i p := (he j).self_of_nhds
    have hd := differentiate_coefficients D v (fun q => A q (s j q)) s
      (fun i => c i j) (hA j) hs (fun i => hc i j) (he j)
    rw [← hb j, hL j, hd]
    change (∑ i, _) - _ = _ + Γ (A p (s j p)) - A p (Γ (s j p))
    rw [hj, map_sum]
    simp only [Finset.sum_add_distrib, map_smul, hb, hΓ, dc']
    abel
  have tr := trace_conjugation_rate b (A p).toLinearMap Γ L dc' rate
  refine ⟨(MDifferentiableAt.sum (t := Finset.univ) (fun i _ => hc i i)).congr_of_eventuallyEq htr, ?_⟩
  change (mfderiv I 𝓘(ℝ,ℝ) _ p) v = _
  rw [htr.mfderiv_eq]
  exact (ScalarFirstJet.rate_sum (fun i => c i i) (fun i => hc i i) v).trans tr.symm

/-- Any smooth tangent endomorphism field has trace derivative equal to
the trace of its actual covariant derivative. The latter is characterized
by differentiating its action on test fields and subtracting the test
field's own derivative. The frame used in the proof is not an input. -/
theorem intrinsic_trace_rate (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    {p : M} (v : TangentSpace I p)
    (A : (q : M) → TangentSpace I q →L[ℝ] TangentSpace I q)
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ,E →L[ℝ] E)) 1
      (fun q => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun r : M => TangentSpace I r →L[ℝ] TangentSpace I r) q (A q)) p)
    (L : TangentSpace I p →ₗ[ℝ] TangentSpace I p)
    (hL : ∀ X : Field, MDiffAt (T% X) p →
      L (X p) = D (fun q => A q (X q)) p v - A p (D X p v)) :
    MDiffAt (fun q => LinearMap.trace ℝ (TangentSpace I q) (A q).toLinearMap) p ∧
    mvfderiv I (fun q => LinearMap.trace ℝ (TangentSpace I q) (A q).toLinearMap) p v =
      LinearMap.trace ℝ (TangentSpace I p) L := by
  classical
  let e := trivializationAt E (TangentSpace I) p
  let β := Module.finBasis ℝ E
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
  let b := e.basisAt β hp
  let s := e.localFrame β
  let Y (j : Fin (Module.finrank ℝ E)) : Field := fun q => A q (s j q)
  let c (i j : Fin (Module.finrank ℝ E)) (q : M) := e.localFrameCoeff I β i q (Y j q)
  have hs (j) : CMDiffAt 1 (T% (s j)) p := contMDiffAt_localFrame_of_mem 1 e β j hp
  have hY (j) : CMDiffAt 1 (T% (Y j)) p := hA.clm_bundle_apply (hs j)
  have hc (i j) : MDiffAt (c i j) p :=
    (contMDiffAt_localFrameCoeff β hp (hY j) i).mdifferentiableAt one_ne_zero
  apply trace_rate_of_frame D v A L b s c
  · intro j; exact e.localFrame_apply_of_mem_baseSet β hp
  · intro j; exact (hs j).mdifferentiableAt one_ne_zero
  · intro j; exact (hY j).mdifferentiableAt one_ne_zero
  · exact hc
  · intro j
    exact e.eventually_eq_localFrame_sum_coeff_smul (I := I) β (s := Y j) hp
  · filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
    rw [LinearMap.trace_eq_matrix_trace ℝ (e.basisAt β hq)]
    simp only [Finset.sum_apply, Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [c, Y, s, e.localFrame_apply_of_mem_baseSet β hq, ContinuousLinearMap.coe_coe] using
      (e.localFrameCoeff_apply_of_mem_baseSet (I := I) β hq (Y i) i).symm
  · intro j; exact hL (s j) ((hs j).mdifferentiableAt one_ne_zero)

end TruthMines.Core.Geometry.Lorentzian.NullOptics
