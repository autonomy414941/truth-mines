module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.NormalFiber

/-! # All-center genuine exponential charts

The fiber equivalence is transported from the ordinary chart velocity
to the native tangent model using its actual differential. Each center
obtains the entire common Whitehead region as its normal target.
-/

@[expose] public noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.ConvexNormalFamily
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
variable {c : OpenPartialHomeomorph M E} {B : Set E}
variable (F : ConvexNormalFamily D c B)

/-- The joint Whitehead region is normal from every one of its points,
with all initial logarithms matching the joint endpoint inverse in the
original chart. -/
theorem normalChart (G : LorentzianMetric I₀ M)
    (met : G.toPseudoRiemannianMetric.Compatible D) (tor : D.torsion = 0)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (oB : IsOpen B) (sub : B ⊆ c.target)
    {p : M} (hp : p ∈ c.symm '' B) :
    ∃ N : NormalChartAt G p, N.connection = D ∧ N.exp.target = c.symm '' B ∧
      ∀ q ∈ c.symm '' B,
        mvfderiv I₀ c p (N.exp.symm q) = (F.endpoints.symm (c p,c q)).2 := by
  have hpc : p ∈ c.source := by
    obtain ⟨x,hx,rfl⟩ := hp
    exact c.map_target (sub hx)
  have hpb : c p ∈ B := by
    obtain ⟨x,hx,rfl⟩ := hp
    rwa [c.right_inv (sub hx)]
  let e := F.fiber oB (c p) hpb
  let C : E →L[ℝ] E := mvfderiv I₀ c p
  have hC : C.IsInvertible := AtlasConnection.mvfderiv_chart_isInvertible c hc hpc
  obtain ⟨L,hL⟩ := hC
  let u : OpenPartialHomeomorph E E := L.toHomeomorph.toOpenPartialHomeomorph
  let exp : OpenPartialHomeomorph E M := (u.trans e).trans c.symm
  have he (v : E) : exp v = c.symm (e (L v)) := rfl
  have hsrc (v : E) : v ∈ exp.source ↔ L v ∈ e.source := by
    constructor
    · intro h
      exact h.1.2
    · intro h
      exact ⟨⟨trivial,h⟩,sub (e.map_source h)⟩
  have htgt : exp.target = c.symm '' B := by
    ext q
    constructor
    · intro h
      exact ⟨c q,h.2.1,c.left_inv h.1⟩
    · rintro ⟨y,hy,rfl⟩
      have qmem := c.map_target (sub hy)
      have cEq := c.right_inv (sub hy)
      refine ⟨qmem,?_⟩
      change c (c.symm y) ∈ (u.trans e).target
      rw [cEq]
      exact ⟨hy,mem_univ _⟩
  have ez : e 0 = c p := congrArg Prod.snd (F.zero _ hpb).2
  have e0 : (0:E) ∈ e.source := (F.zero _ hpb).1
  have ex0 : (0:E) ∈ exp.source := (hsrc 0).2 (by rw [map_zero]; exact e0)
  have p0 : exp 0 = p := by rw [he,map_zero,ez,c.left_inv hpc]
  have epos : ∀ v ∈ exp.source, ContMDiffAt I₀ I₀ ∞ exp v := by
    intro v hv
    have hv' := (hsrc v).mp hv
    have h := ((F.fiber_smooth oB hpb).contDiffAt (e.open_source.mem_nhds hv')).comp v
      L.contDiff.contDiffAt
    have csm := contMDiffAt_symm_of_mem_maximalAtlas hc (sub (e.map_source hv'))
    change ContMDiffAt I₀ I₀ ∞ ((c.symm : E → M) ∘ ((e : E → E) ∘ (L : E → E))) v
    exact csm.comp v h.contMDiffAt
  have invsm : ∀ q ∈ exp.target, ContMDiffAt I₀ I₀ ∞ exp.symm q := by
    intro q hq
    have csm := contMDiffAt_of_mem_maximalAtlas hc hq.1
    have esm := ((F.fiber_inverse_smooth oB hpb).contDiffAt (oB.mem_nhds hq.2.1)).contMDiffAt
      |>.comp q csm
    have Lsm : ContDiffAt ℝ ∞ (L.symm : E → E) (e.symm (c q)) := L.symm.contDiff.contDiffAt
    change ContMDiffAt I₀ I₀ ∞ ((L.symm : E → E) ∘ ((e.symm : E → E) ∘ (c : M → E))) q
    exact Lsm.contMDiffAt.comp q esm
  have atlas := OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn exp.symm
    (fun q hq => (invsm q hq).contMDiffWithinAt) (fun v hv => (epos v hv).contMDiffWithinAt)
  have star : StarConvex ℝ (0:E) exp.source := by
    intro v hv a b ha hb hab
    simp only [smul_zero,zero_add]
    apply (hsrc _).mpr
    rw [map_smul]
    have H := F.star (c p,L v) ((hsrc _).mp hv) b ⟨hb,by linarith⟩
    exact H
  have der : mfderiv I₀ I₀ (exp : E → M) 0 = ContinuousLinearMap.id ℝ E := by
    have hE : HasFDerivAt (e : E → E) (ContinuousLinearMap.id ℝ E) 0 :=
      F.derivative_zero _ hpb
    have hEL : HasFDerivAt (fun v : E => e (L v)) L.toContinuousLinearMap 0 := by
      have hE' : HasFDerivAt (e : E → E) (ContinuousLinearMap.id ℝ E) (L 0) := by simpa using hE
      simpa [Function.comp_def] using hE'.comp 0 L.toContinuousLinearMap.hasFDerivAt
    have hCE : MDifferentiableAt I₀ I₀ c.symm (e (L 0)) := by
      rw [map_zero,ez]
      exact (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hpc)).mdifferentiableAt (by simp)
    change mfderiv I₀ I₀ (c.symm ∘ fun v : E => e (L v)) 0 = _
    rw [mfderiv_comp 0 hCE hEL.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hEL.fderiv]
    rw [map_zero,ez]
    have cMD : c.MDifferentiable I₀ I₀ :=
      ⟨fun q hq => (contMDiffAt_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt,
        fun q hq => (contMDiffAt_symm_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩
    apply ContinuousLinearMap.ext
    intro v
    change mfderiv I₀ I₀ c.symm (c p) (L v) = v
    rw [show L v = mfderiv I₀ I₀ c p v from DFunLike.congr_fun hL v]
    exact (cMD.mfderiv hpc).left_inv v
  have ray : ∀ v ∈ exp.source, ∃ a b : ℝ, a < 0 ∧ 1 < b ∧
    ∃ γ : ℝ → M, IsGeodesicOn D γ (Ioo a b) ∧
      γ 0 = p ∧ (curveVelocity (I := I₀) γ 0 : E) = v ∧ γ 1 = exp v ∧
      ∀ t ∈ Icc (0:ℝ) 1, γ t = exp (t • v) := by
    intro v hv
    let z : E × E := (c p,L v)
    have zs : z ∈ F.endpoints.source := (hsrc v).mp hv
    have qt : F.endpoints z ∈ B ×ˢ B := F.target_eq ▸ F.endpoints.map_source zs
    have ze : F.endpoints z = (c p,e (L v)) := Prod.ext (F.base z zs) rfl
    have zinv : F.endpoints.symm (c p,e (L v)) = z := by
      rw [←ze,F.endpoints.left_inv zs]
    let γ : ℝ → M := fun t => c.symm (F.interpolation (t,(c p,e (L v))))
    obtain ⟨g,g0,g1,vel,_,_⟩ := F.segment (c p) hpb (e (L v)) (e.map_source ((hsrc v).mp hv))
    change IsGeodesicOn D γ (Ioo (-2:ℝ) 2) at g
    change γ 0 = c.symm (c p) at g0
    change γ 1 = c.symm (e (L v)) at g1
    change chartVelocity c γ 0 = (F.endpoints.symm (c p,e (L v))).2 at vel
    rw [zinv] at vel
    rw [c.left_inv hpc] at g0
    refine ⟨-2,2,by norm_num,by norm_num,γ,g,g0,?_,g1,?_⟩
    · apply L.injective
      have eC : (show E →L[ℝ] E from mvfderiv I₀ c (γ 0)) = C := by
        dsimp [C]
        rw [g0]
      have h' : C (curveVelocity (I := I₀) γ 0) = L v := by
        change (show E →L[ℝ] E from mvfderiv I₀ c (γ 0)) (curveVelocity (I := I₀) γ 0) = L v at vel
        rwa [eC] at vel
      exact (DFunLike.congr_fun hL (curveVelocity (I := I₀) γ 0)).trans h'
    · intro t ht
      have h := F.radial z zs t ht
      rw [ze] at h
      change e (t • L v) = F.interpolation (t,(c p,e (L v))) at h
      rw [he,map_smul]
      exact congrArg c.symm h.symm
  let N : NormalChartAt G p := ⟨D,met,tor,exp,atlas,ex0,star,p0,der,ray⟩
  refine ⟨N,rfl,htgt,?_⟩
  intro q hq
  change C (L.symm (e.symm (c q))) = (F.endpoints.symm (c p,c q)).2
  rw [←hL]
  exact L.apply_symm_apply _

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.ConvexNormalFamily
