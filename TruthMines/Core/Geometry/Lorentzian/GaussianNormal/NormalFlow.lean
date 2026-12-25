module

public import TruthMines.Core.Geometry.Lorentzian.NormalCoordinates
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.CurveConnection
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! # The normal geodesic collar of a genuine spacelike marking

In an actual chart the smooth geodesic spray evolves the true initial
spatial parametrization and the prescribed (unscaled) unit normal. The
inverse function theorem applies with precisely the initial derivative
already established for the spacelike collar.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Metric
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian
open GeodesicExponential
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Iₚ" => 𝓘(ℝ,ℝ × X)
local notation "Conn" => CovariantDerivative Iₘ V (TangentSpace Iₘ : M → Type _)

/-- A local two-sided collar traced out by true normal geodesics, in the
original spatial parametrization, with a product domain and the exact
initial differential. -/
theorem SpacelikeMarking.exists_normalGeodesicCollar (m : SpacelikeMarking G X S)
    (dim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (u : OpenPartialHomeomorph S X) (c : OpenPartialHomeomorph M V)
    (hu : u ∈ IsManifold.maximalAtlas Iₛ ∞ S) (hc : c ∈ IsManifold.maximalAtlas Iₘ ∞ M)
    {p : S} (pu : p ∈ u.source) (pc : m.map p ∈ c.source)
    (D : Conn) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U) :
    ∃ (k : OpenPartialHomeomorph (ℝ × X) V) (δ : ℝ) (W : Set X),
      0 < δ ∧ IsOpen W ∧ u p ∈ W ∧ k.source = Ioo (-δ) δ ×ˢ W ∧ k.target ⊆ c.target ∧
      ContDiffOn ℝ ∞ (k : ℝ × X → V) k.source ∧ ContDiffOn ℝ ∞ (k.symm : V → ℝ × X) k.target ∧
      (∀ y ∈ W, y ∈ u.target ∧ m.map (u.symm y) ∈ c.source ∧
        k (0,y) = m.parameter u c y ∧ fderiv ℝ k (0,y) =
          SpacelikeCollar.collarTangent (fderiv ℝ (m.parameter u c) y) (m.normalCoordinates u c y)) ∧
      ∀ y ∈ W, IsGeodesicOn D (fun t => c.symm (k (t,y))) (Ioo (-δ) δ) := by
  obtain ⟨W₀,k₀,oW₀,qW₀,initialBounds,_,k₀mem,_,_,sk₀,si₀,jet₀⟩ :=
    m.local_collar dim u c hu hc pu pc
  let q := u p
  let i := m.parameter u c
  let n := m.normalCoordinates u c
  let z (y : X) : V × V := (i y,n y)
  let b := Module.finBasis ℝ V
  let Γ := fun y => AtlasChart.connectionSymbol b c D (c.symm y)
  have hs (y : X) (hy : y ∈ W₀) := m.coordinates_smooth u c hu hc (initialBounds y hy).1 (initialBounds y hy).2
  have hi : ContDiffOn ℝ ∞ i W₀ := fun y hy => (hs y hy).1.contDiffWithinAt
  have hn : ContDiffOn ℝ ∞ n W₀ := fun y hy => (hs y hy).2.1.contDiffWithinAt
  have hz : ContDiffOn ℝ ∞ z W₀ := hi.prodMk hn
  have hq : i q ∈ c.target := c.map_source (initialBounds q qW₀).2
  have hSpray := chartSpray_smooth b c hc D hreg
  obtain ⟨φ,δ,r,hδ,hr,_,hdom,hzero,hder,_,_,hφ⟩ :=
    TruthMines.Core.Analysis.ODE.exists_autonomous_smooth_flow (E := V × V) (n := ∞)
      (by simp) le_rfl (c.open_target.prod isOpen_univ) hSpray (x₀ := z q) ⟨hq,trivial⟩
  obtain ⟨W,hWsub,oW,qW⟩ := _root_.mem_nhds_iff.mp (inter_mem (oW₀.mem_nhds qW₀)
    ((hz.contDiffAt (oW₀.mem_nhds qW₀)).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))))
  have hinit (y : X) (hy : y ∈ W) : z y ∈ ball (z q) r := (hWsub hy).2
  have hW₀ : W ⊆ W₀ := fun _ hy => (hWsub hy).1
  let J := Ioo (-δ) δ
  let N := J ×ˢ W
  have h0 : (0:ℝ) ∈ J := ⟨by linarith,hδ⟩
  have oN : IsOpen N := isOpen_Ioo.prod oW
  let f (a : ℝ × X) : V := (φ a.1 (z a.2)).1
  have hf : ContDiffOn ℝ ∞ f N := by
    apply contDiff_fst.comp_contDiffOn
    exact hφ.comp (contDiff_fst.contDiffOn.prodMk ((hz.mono hW₀).comp contDiff_snd.contDiffOn
      (fun _ h => h.2))) (fun a ha => ⟨ha.1,hinit a.2 ha.2⟩)
  have htarget (a : ℝ × X) (ha : a ∈ N) : f a ∈ c.target := (hdom ha.1 (hinit a.2 ha.2)).1
  have f0 (y : X) (hy : y ∈ W) : f (0,y) = i y := by
    change (φ 0 (z y)).1 = i y
    rw [hzero (hinit y hy)]
  have htime (y : X) (hy : y ∈ W) (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (fun s => f (s,y)) (φ t (z y)).2 t := by
    simpa [f,spray,Function.comp_def] using
      (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t (hder ht (hinit y hy))
  have hjet (y : X) (hy : y ∈ W) : fderiv ℝ f (0,y) =
      SpacelikeCollar.collarTangent (fderiv ℝ i y) (n y) := by
    let L := fderiv ℝ f (0,y)
    have hd : HasFDerivAt f L (0,y) := ((hf.contDiffAt (oN.mem_nhds ⟨h0,hy⟩)).differentiableAt (by simp)).hasFDerivAt
    have hpath : HasDerivAt (fun t : ℝ => (t,y)) ((1:ℝ),0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 y)
    have ht := hd.comp_hasDerivAt 0 hpath
    have ht' := htime y hy 0 h0
    rw [hzero (hinit y hy)] at ht'
    have hv : L (1,0) = n y := ht.unique ht'
    have hd' := hd.comp y ((ContinuousLinearMap.inr ℝ ℝ X).hasFDerivAt (x := y))
    have ee : i =ᶠ[𝓝 y] f ∘ (ContinuousLinearMap.inr ℝ ℝ X) := by
      filter_upwards [oW.mem_nhds hy] with a ha
      exact (f0 a ha).symm
    have hD := (hd'.congr_of_eventuallyEq ee).unique
      (((hi.contDiffAt (oW₀.mem_nhds (hW₀ hy))).differentiableAt (by simp)).hasFDerivAt)
    have hx (v : X) : L (0,v) = fderiv ℝ i y v := DFunLike.congr_fun hD v
    apply ContinuousLinearMap.ext
    intro a
    change L a = fderiv ℝ i y a.2 + a.1 • n y
    have ha : a = a.1 • ((1:ℝ),(0:X)) + (0,a.2) := by ext <;> simp
    conv_lhs => rw [ha,map_add,map_smul,hv,hx]
    exact add_comm _ _
  have geodesic (y : X) (hy : y ∈ W) : IsGeodesicOn D (fun t => c.symm (f (t,y))) J := by
    let γ := fun t => c.symm (f (t,y))
    have hp (t : ℝ) (ht : t ∈ J) : γ t ∈ c.source := c.map_target (htarget _ ⟨ht,hy⟩)
    have hchart (t : ℝ) (ht : t ∈ J) : c (γ t) = f (t,y) := c.right_inv (htarget _ ⟨ht,hy⟩)
    have hγ (t : ℝ) (ht : t ∈ J) : ContMDiffAt 𝓘(ℝ,ℝ) Iₘ ∞ γ t := by
      have h := (hf.contDiffAt (oN.mem_nhds ⟨ht,hy⟩)).comp t (contDiffAt_id.prodMk contDiffAt_const)
      exact (contMDiffAt_symm_of_mem_maximalAtlas hc (htarget _ ⟨ht,hy⟩)).comp t h.contMDiffAt
    have hvel (t : ℝ) (ht : t ∈ J) : chartVelocity c γ t = (φ t (z y)).2 := by
      have ee : (fun s => c (γ s)) =ᶠ[𝓝 t] fun s => f (s,y) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact hchart s hs
      exact (chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc (hp t ht)) (hγ t ht)).unique
        ((htime y hy t ht).congr_of_eventuallyEq ee)
    refine ⟨fun t ht => (hγ t ht).contMDiffWithinAt,?_⟩
    intro d hd t ht hdp
    have hv : HasDerivAt (fun s => (φ s (z y)).2)
        (-Γ (φ t (z y)).1 (φ t (z y)).2 (φ t (z y)).2) t := by
      simpa [spray,Function.comp_def] using
        (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt t (hder ht (hinit y hy))
    have ee : chartVelocity c γ =ᶠ[𝓝 t] fun s => (φ s (z y)).2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hvel s hs
    have hv' : HasDerivAt (chartVelocity c γ)
        (-AtlasChart.connectionSymbol b c D (γ t) (chartVelocity c γ t) (chartVelocity c γ t)) t := by
      rw [hvel t ht]
      exact hv.congr_of_eventuallyEq ee
    have hh := chart_rate_transfer b c d hc hd D γ t (hγ t ht) (hp t ht) hdp hv'
    rwa [AtlasChart.connectionSymbol_apply b d hd D hdp] at hh
  have k₀MD : k₀.MDifferentiable Iₚ Iₘ :=
    ⟨fun x hx => ((sk₀ x hx).differentiableWithinAt (by simp)).mdifferentiableWithinAt,
      fun x hx => ((si₀ x hx).differentiableWithinAt (by simp)).mdifferentiableWithinAt⟩
  let P : (ℝ × X) ≃L[ℝ] V := by
    change TangentSpace Iₚ ((0:ℝ),q) ≃L[ℝ] TangentSpace Iₘ (k₀ (0,q))
    exact k₀MD.mfderiv k₀mem
  have hP : (P : (ℝ × X) →L[ℝ] V) = SpacelikeCollar.collarTangent (fderiv ℝ i q) (n q) := by
    change mvfderiv Iₚ k₀ (0,q) = _
    rw [mvfderiv_eq_fderiv,(jet₀ q qW₀).2]
    ext v
    rfl
  have d : HasFDerivAt f (P : (ℝ × X) →L[ℝ] V) (0,q) := by
    rw [hP,←hjet q qW]
    exact ((hf.contDiffAt (oN.mem_nhds ⟨h0,qW⟩)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨k,keq,kq,ksub,sk,si⟩ := SpacelikeCollar.smoothInverseOn oN hf ⟨h0,qW⟩ P d
  obtain ⟨ε,hε,εsub⟩ := Metric.isOpen_iff.mp k.open_source (0,q) kq
  let R := Ioo (-ε) ε ×ˢ ball q ε
  have oR : IsOpen R := isOpen_Ioo.prod isOpen_ball
  have Rsub : R ⊆ k.source := by
    intro a ha
    apply εsub
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
    exact ⟨abs_lt.mpr ha.1,ha.2⟩
  have r0 : (0:ℝ) ∈ Ioo (-ε) ε := ⟨by linarith,hε⟩
  let k' := k.restrOpen R oR
  have src : k'.source = R := inter_eq_right.mpr Rsub
  have k'eq : (k' : ℝ × X → V) = f := keq
  have nsub : R ⊆ N := Rsub.trans ksub
  refine ⟨k',ε,ball q ε,hε,isOpen_ball,mem_ball_self hε,src,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hy := k'.map_target hx
    have h := htarget _ (nsub (src ▸ hy))
    rw [←k'eq,k'.right_inv hx] at h
    exact h
  · exact sk.mono (fun a ha => ha.1)
  · exact si.mono (fun a ha => ha.1)
  · intro y hy
    have h := (nsub (show ((0:ℝ),y) ∈ R from ⟨r0,hy⟩)).2
    refine ⟨(initialBounds y (hW₀ h)).1,(initialBounds y (hW₀ h)).2,?_,?_⟩
    · rw [k'eq,f0 y h]
    · rw [k'eq,hjet y h]
  · intro y hy
    have h := (nsub (show ((0:ℝ),y) ∈ R from ⟨r0,hy⟩)).2
    have g := geodesic y h
    have Jsub : Ioo (-ε) ε ⊆ J := fun t ht => (nsub (show (t,y) ∈ R from ⟨ht,hy⟩)).1
    rw [k'eq]
    exact ⟨g.1.mono Jsub,fun d hd t ht hp => g.2 d hd t (Jsub ht) hp⟩

end TruthMines.Core.Geometry.Lorentzian
