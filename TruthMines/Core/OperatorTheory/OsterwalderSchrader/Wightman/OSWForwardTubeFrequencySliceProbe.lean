import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualFullR0R1R2R4R5Probe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeHalfPlaneProbe

noncomputable section
open Set Function Filter Complex MeasureTheory FourierTransform
open scoped Topology SchwartzMap FourierTransform
open WightmanTemporalSliceProbe

namespace OSWForwardTubeFrequencySlice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact Schwartz partial Fourier slicing preserves compact spectral
support in one distinguished time momentum. The other momentum
coordinates are fully coupled in the test and not restricted. -/
theorem actual_timeSlice_support {K : Set ℝ} (hK : IsClosed K)
    (q : 𝓢(Box E,ℂ)) (hq : tsupport (q : Box E→ℂ) ⊆ (fun z : Box E=>z.fst) ⁻¹' K) (x : E) :
    tsupport ((𝓕⁻ (timeSlice x (𝓕 q)) : 𝓢(ℝ,ℂ)) : ℝ→ℂ) ⊆ K := by
  apply closure_minimal ?_ hK
  intro p hp
  by_contra hpK
  have hq0 (y : E) : q (pack p y) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hy => hpK (hq hy))
  have h := congrFun (actual_sliceMomentum q x) p
  rw [mem_support,h] at hp
  exact hp (by simp [sliceMomentum,hq0])

/-- A one-variable contour argument can be applied to an arbitrary
joint Schwartz test, using the existing exact partial Fourier slice
and a single product-Haar Fubini step. The kernel is allowed polynomial
growth; this interface asks only for the actual paired integrability. -/
theorem compact_frequency_timeSlice_vanish {f : Box E→ℂ} {K : Set ℝ}
    (hK : IsCompact K) (q : 𝓢(Box E,ℂ))
    (hq : tsupport (q : Box E→ℂ) ⊆ (fun z : Box E=>z.fst) ⁻¹' K)
    (hI : Integrable (fun z : Box E => (𝓕 q) z*f z))
    (hSlice : ∀ (x : E) (g : 𝓢(ℝ,ℂ)), HasCompactSupport (g : ℝ→ℂ) →
      tsupport (g : ℝ→ℂ) ⊆ K → (∫ t : ℝ,(𝓕 g) t*f (pack t x))=0) :
    (∫ z : Box E,(𝓕 q) z*f z)=0 := by
  let P (z : Box E) := (𝓕 q) z*f z
  have hIP : Integrable (fun p : ℝ×E => P (pack p.1 p.2))
      ((volume:Measure ℝ).prod (volume:Measure E)) := by
    simpa only [P,pack,Measure.volume_eq_prod,Function.comp_def] using
      (WithLp.volume_preserving_toLp (U:=ℝ) (V:=E)).integrable_comp_of_integrable hI
  change (∫ z : Box E,P z)=0
  calc
    _ = ∫ p : ℝ×E,P (pack p.1 p.2) := by
      simpa only [pack] using ((WithLp.volume_preserving_toLp (U:=ℝ) (V:=E)).integral_comp
         (MeasurableEquiv.toLp 2 (ℝ×E)).measurableEmbedding P).symm
    _ = ∫ x : E,∫ t : ℝ,P (pack t x) := integral_prod_symm _ hIP
    _ = 0 := by
      have hzero (x : E) : (∫ t : ℝ,P (pack t x))=0 := by
        let g := 𝓕⁻ (timeSlice x (𝓕 q))
        have hg := actual_timeSlice_support hK.isClosed q hq x
        have hgC : HasCompactSupport (g : ℝ→ℂ) := hK.of_isClosed_subset (isClosed_tsupport _) hg
        have e (t : ℝ) : P (pack t x)=(𝓕 g) t*f (pack t x) := by
          simp only [P,g,fourier_fourierInv_eq,timeSlice_apply]
        simp_rw [e]
        exact hSlice x g hgC hg
      simp [hzero]

section Axis

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]

abbrev Perp (e : M) := (Submodule.span ℝ {e})ᗮ

private theorem axis_perp (e : M) (p : Perp e) : inner ℝ e (p:M)=0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.property

private theorem axis_unit_inner (e : M) (he : ‖e‖=1) : inner ℝ e e=1 := by
  rw [real_inner_self_eq_norm_sq,he,one_pow]

private theorem axis_inner_add (e : M) (he : ‖e‖=1) (t : ℝ) (p : Perp e) :
    inner ℝ e (t • e+(p:M))=t := by
  rw [inner_add_right,real_inner_smul_right,axis_unit_inner e he,axis_perp,mul_one,add_zero]

private def timeAxisLinear (e : M) (he : ‖e‖=1) : Box (Perp e) ≃ₗ[ℝ] M where
  toFun y := y.fst • e+(y.snd:M)
  invFun x := pack (inner ℝ e x) ⟨x-(inner ℝ e x) • e, by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_right,real_inner_smul_right,axis_unit_inner e he,mul_one,sub_self]⟩
  left_inv y := by
    apply (WithLp.equiv 2 (ℝ×Perp e)).injective
    refine Prod.ext (axis_inner_add e he y.fst y.snd) ?_
    apply Subtype.ext
    change y.fst • e + (y.snd:M) - inner ℝ e (y.fst • e+(y.snd:M)) • e=(y.snd:M)
    rw [axis_inner_add e he]
    abel
  right_inv x := by change inner ℝ e x • e+(x-inner ℝ e x • e)=x; abel
  map_add' x y := by change (x.fst+y.fst) • e+((x.snd:M)+(y.snd:M))=_
                     rw [add_smul]; abel
  map_smul' c x := by
    change (c*x.fst) • e+c • (x.snd:M)=c • (x.fst • e+(x.snd:M))
    rw [smul_add,mul_smul]

/-- Orthogonal coordinates along a prescribed translation, so Fourier
space splits along the actual dual momentum and no Jacobian is lost. -/
def timeAxisIso (e : M) (he : ‖e‖=1) : Box (Perp e) ≃ₗᵢ[ℝ] M where
  toLinearEquiv := timeAxisLinear e he
  norm_map' := ((timeAxisLinear e he).toLinearMap.isometryOfInner (by
    intro x y
    rw [WithLp.prod_inner_apply]
    change inner ℝ (x.fst • e+(x.snd:M)) (y.fst • e+(y.snd:M)) =
      inner ℝ x.fst y.fst + inner ℝ (x.snd:M) (y.snd:M)
    have hreal : inner ℝ x.fst y.fst=x.fst*y.fst := by simp [mul_comm]
    rw [hreal]
    have hx : inner ℝ (x.snd:M) e=0 := by rw [real_inner_comm]; exact axis_perp _ _
    simp [inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_left,
      hx,axis_perp,he,mul_comm])).norm_map

@[simp] theorem timeAxisIso_apply (e : M) (he : ‖e‖=1) (t : ℝ) (p : Perp e) :
    timeAxisIso e he (pack t p)=t • e+(p:M) := rfl

@[simp] theorem timeAxisIso_coord (e : M) (he : ‖e‖=1) (y : Box (Perp e)) :
    inner ℝ e (timeAxisIso e he y)=y.fst :=
  axis_inner_add e he y.fst y.snd

variable [FiniteDimensional ℝ M] [MeasurableSpace M] [BorelSpace M]

theorem fourier_timeAxis_pull (e : M) (he : ‖e‖=1) (q : 𝓢(M,ℂ)) (x : Box (Perp e)) :
    (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (timeAxisIso e he).toContinuousLinearEquiv q)) x =
     (𝓕 q) (timeAxisIso e he x) := by
  let T := timeAxisIso e he
  change 𝓕 ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ T.toContinuousLinearEquiv q):Box (Perp e)→ℂ) x =
    𝓕 (q:M→ℂ) (T x)
  rw [Real.fourier_eq',Real.fourier_eq']
  let f (w : M) := Complex.exp (↑(-2*Real.pi*inner ℝ w (T x))*I) • q w
  change (∫ y : Box (Perp e),Complex.exp (↑(-2*Real.pi*inner ℝ y x)*I) • q (T y))=∫ w,f w
  calc
    _ = ∫ y : Box (Perp e), f (T y) := by simp only [f,T.inner_map_map]
    _ = _ := T.measurePreserving.integral_comp T.toHomeomorph.toMeasurableEquiv.measurableEmbedding f

theorem compact_axis_frequency_vanish (e : M) (he : ‖e‖=1) {C : Set ℝ}
    (hC : IsCompact C) (q : 𝓢(M,ℂ))
    (hq : tsupport (q:M→ℂ) ⊆ {p | inner ℝ e p∈C})
    (f : M→ℂ) (hI : Integrable (fun x : M=>(𝓕 q) x*f x))
    (hSlice : ∀ (x : Perp e) (g : 𝓢(ℝ,ℂ)), HasCompactSupport (g:ℝ→ℂ) →
      tsupport (g:ℝ→ℂ) ⊆ C → (∫ t : ℝ,(𝓕 g) t*f (t • e+(x:M)))=0) :
    (∫ x : M,(𝓕 q) x*f x)=0 := by
  let T := timeAxisIso e he
  let p := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ T.toContinuousLinearEquiv q
  have hp : tsupport (p:Box (Perp e)→ℂ) ⊆ (fun x : Box (Perp e)=>x.fst) ⁻¹' C := by
    change tsupport ((q:M→ℂ) ∘ (T.toHomeomorph:Box (Perp e)→M)) ⊆ _
    rw [tsupport_comp_eq_preimage (q:M→ℂ) T.toHomeomorph]
    intro y hy
    have h : inner ℝ e (T y)∈C := hq hy
    simpa [T] using h
  have hComp : Integrable (fun x : Box (Perp e)=>(𝓕 p) x*(f∘T) x) := by
    simp only [p,T,fourier_timeAxis_pull,Function.comp_apply]
    exact T.measurePreserving.integrable_comp_of_integrable hI
  have h := compact_frequency_timeSlice_vanish hC p hp hComp
    (fun x g hgC hgS => by
      simpa only [Function.comp_apply,T,timeAxisIso_apply] using hSlice x g hgC hgS)
  simp only [p,T,fourier_timeAxis_pull,Function.comp_apply] at h
  exact (T.measurePreserving.integral_comp T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun x : M => (𝓕 q) x*f x)).symm.trans h

end Axis

#print axioms actual_timeSlice_support
#print axioms compact_frequency_timeSlice_vanish
#print axioms fourier_timeAxis_pull
#print axioms compact_axis_frequency_vanish
end OSWForwardTubeFrequencySlice
