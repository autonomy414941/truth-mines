module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.Development
public import TruthMines.Core.Geometry.Lorentzian.MGHD.CausalConvexity

/-!
# Maximal common globally hyperbolic subdevelopment

Given two globally hyperbolic developments `D₁, D₂` of the same intrinsic
initial data `a` that admit at least one common Cauchy neighborhood around
their marked hypersurfaces, there exists a **unique maximal** common
globally hyperbolic subdevelopment `(Ω₁, Ω₂, ψ)`:

* `Ω₁ ⊆ D₁.M`, `Ω₂ ⊆ D₂.M` are open, contain `range marking.map`,
  and satisfy `IsCauchyOn (range marking.map) Ωᵢ`.
* `ψ : OpenPartialHomeomorph D₁.M D₂.M` has source `Ω₁`, target `Ω₂`, is a
  smooth time-orientation-preserving isometry fixing the marking and unit
  normal, and extends every other common Cauchy isometry.
* Both `Ω₁` and `Ω₂` are causally convex (`causalDiamond_subset_of_cauchy_open`).

See Choquet-Bruhat--Geroch (1969), Ringström Ch. 16 (Prop. 16.5), and
Sbierski (2016, §2.2).
-/

@[expose] public section
set_option autoImplicit false

open Set Filter Bundle Topology
open scoped ContDiff Manifold

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

noncomputable section

universe uM₁ uM₂ uX uS uV

/-- A connected component `J_U` of `J ∩ γ ⁻¹' U` inherits endpoint-freeness in `U`
whenever `γ` is continuous on the open interval `J` and endpoint-free in a larger
set `W ⊇ U`. -/
theorem endpointFreeOn_connectedComponentIn {M : Type*} [TopologicalSpace M] [T2Space M]
    {γ : ℝ → M} {J : Set ℝ} {W U : Set M} {t₀ : ℝ}
    (oJ : IsOpen J) (ordJ : J.OrdConnected) (oU : IsOpen U) (hUW : U ⊆ W)
    (hcont : ContinuousOn γ J) (hfree : EndpointFreeOn γ J W)
    (ht₀ : t₀ ∈ J ∩ γ ⁻¹' U) :
    EndpointFreeOn γ (connectedComponentIn (J ∩ γ ⁻¹' U) t₀) U :=
  CausalCurve.no_endpoints_component oJ ordJ hcont oU hUW hfree ht₀

variable {X : Type uX} {S : Type uS}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S]
  {a : VacuumInitialData X S}
  {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]

/-- Two local isometries between `D₁` and `D₂` fixing the marking and its unit
normal have identical differentials at every point of `range D₁.marking.map`,
provided `finrank ℝ (ℝ × X) = finrank ℝ V`. -/
theorem mfderiv_eq_of_fixes_marking_normal
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {e₁ e₂ : OpenPartialHomeomorph D₁.M D₂.M}
    (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (iso₁ : D₁.metric.IsLocalIsometry D₂.metric e₁)
    (iso₂ : D₁.metric.IsLocalIsometry D₂.metric e₂)
    (s : S) (hs₁ : D₁.marking.map s ∈ e₁.source) (hs₂ : D₁.marking.map s ∈ e₂.source)
    (hf₁ : ∀ t : S, e₁ (D₁.marking.map t) = D₂.marking.map t)
    (hf₂ : ∀ t : S, e₂ (D₁.marking.map t) = D₂.marking.map t)
    (hn₁ : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ (D₁.marking.map s) (D₁.marking.normal s) =
      (D₂.marking.normal s : V))
    (hn₂ : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ (D₁.marking.map s) (D₁.marking.normal s) =
      (D₂.marking.normal s : V)) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ (D₁.marking.map s) =
      (hf₁ s |>.trans (hf₂ s).symm) ▸ mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ (D₁.marking.map s) := by
  let p := D₁.marking.map s
  let L₁ : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ p
  let L₂ : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ p
  suffices hLL : L₁ = L₂ by
    have heq : e₁ p = e₂ p := (hf₁ s).trans (hf₂ s).symm
    have hcast : ∀ {q₁ q₂ : D₂.M} (hq : q₁ = q₂)
        (A : TangentSpace 𝓘(ℝ, V) p →L[ℝ] TangentSpace 𝓘(ℝ, V) q₁)
        (B : TangentSpace 𝓘(ℝ, V) p →L[ℝ] TangentSpace 𝓘(ℝ, V) q₂),
        (∀ v : V, (A v : V) = (B v : V)) → A = hq ▸ B := by
      rintro _ _ rfl A B hAB
      exact ContinuousLinearMap.ext fun v => hAB v
    exact hcast heq _ _ fun v => congrArg (fun L : V →L[ℝ] V => L v) hLL
  let dm : TangentSpace 𝓘(ℝ, X) s →L[ℝ] TangentSpace 𝓘(ℝ, V) p :=
    mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) D₁.marking.map s
  have hL_tang (u : TangentSpace 𝓘(ℝ, X) s) : L₁ (dm u) = L₂ (dm u) := by
    have hd₁ := (iso₁.1.contMDiffAt (e₁.open_source.mem_nhds hs₁)).mdifferentiableAt (by simp)
    have hd₂ := (iso₂.1.contMDiffAt (e₂.open_source.mem_nhds hs₂)).mdifferentiableAt (by simp)
    have hdm := D₁.marking.embedded.contMDiff.mdifferentiableAt (x := s) (by simp)
    have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₁ p (dm u) =
        mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) D₂.marking.map s u := by
      rw [← mfderiv_comp_apply s hd₁ hdm u]
      have : (e₁ : D₁.M → D₂.M) ∘ D₁.marking.map = D₂.marking.map := funext hf₁
      rw [this]
    have h2 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e₂ p (dm u) =
        mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) D₂.marking.map s u := by
      rw [← mfderiv_comp_apply s hd₂ hdm u]
      have : (e₂ : D₁.M → D₂.M) ∘ D₁.marking.map = D₂.marking.map := funext hf₂
      rw [this]
    exact h1.trans h2.symm
  have hL_norm : L₁ (D₁.marking.normal s) = L₂ (D₁.marking.normal s) :=
    hn₁.trans hn₂.symm
  let T : ℝ × TangentSpace 𝓘(ℝ, X) s →ₗ[ℝ] V :=
    { toFun := fun ⟨t, u⟩ => t • (D₁.marking.normal s : V) + (dm u : V)
      map_add' := fun ⟨t₁, u₁⟩ ⟨t₂, u₂⟩ => by
        change (t₁ + t₂) • (D₁.marking.normal s : V) + (dm (u₁ + u₂) : V) =
          (t₁ • (D₁.marking.normal s : V) + (dm u₁ : V)) + (t₂ • (D₁.marking.normal s : V) + (dm u₂ : V))
        rw [add_smul, map_add, add_add_add_comm]
      map_smul' := fun c ⟨t, u⟩ => by
        change (c * t) • (D₁.marking.normal s : V) + (dm (c • u) : V) =
          c • (t • (D₁.marking.normal s : V) + (dm u : V))
        rw [smul_add, mul_smul, map_smul] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨t, u⟩ ht
    change t • (D₁.marking.normal s : V) + (dm u : V) = 0 at ht
    have hpair := congrArg (fun w => D₁.metric.form p (D₁.marking.normal s) w) ht
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at hpair
    have hu_orth : D₁.metric.form p (D₁.marking.normal s) (dm u : V) = 0 := D₁.marking.orth s u
    have hunit : D₁.metric.form p (D₁.marking.normal s) (D₁.marking.normal s) = -1 := D₁.marking.unit s
    rw [hunit, hu_orth] at hpair
    have hpair : t = 0 := by linarith
    have hu0 : u = 0 := by
      by_contra hne
      have hsp := D₁.marking.spacelike s u hne
      have hdmu : (dm u : V) = 0 := by simpa [hpair] using ht
      change 0 < D₁.metric.form p (dm u : V) (dm u : V) at hsp
      rw [hdmu, map_zero] at hsp
      exact lt_irrefl 0 hsp
    exact Prod.ext hpair hu0
  have hT_surj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hT_inj
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨⟨t, u⟩, rfl⟩ := hT_surj v
  let nV : V := D₁.marking.normal s
  let wV : V := dm u
  have hv : T (t, u) = t • nV + wV := rfl
  change L₁ (T (t, u)) = L₂ (T (t, u))
  rw [hv, map_add, map_add, map_smul, map_smul]
  exact congrArg₂ (· + ·) (congrArg (t • ·) hL_norm) (hL_tang u)

/-- A common globally hyperbolic subdevelopment of `D₁` and `D₂`. -/
structure CommonSubdev
    (D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V) (D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V) where
  /-- Partial homeomorphism between open Cauchy neighborhoods in `D₁.M` and `D₂.M`. -/
  map : OpenPartialHomeomorph D₁.M D₂.M
  /-- Smooth Lorentzian local isometry on `map.source`. -/
  isometry : D₁.metric.IsLocalIsometry D₂.metric map
  /-- Preserves future timelike orientation everywhere on `map.source`. -/
  preserves_orient : D₁.orient.Preserves D₂.orient map
  /-- Initial hypersurface of `D₁` lies in `map.source`. -/
  marking_sub : range D₁.marking.map ⊆ map.source
  /-- Fixes the marked hypersurface pointwise. -/
  fixes_marking : ∀ s : S, map (D₁.marking.map s) = D₂.marking.map s
  /-- Fixes the chosen future unit normal pointwise. -/
  fixes_normal : ∀ s : S, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) map (D₁.marking.map s) (D₁.marking.normal s) =
    (D₂.marking.normal s : V)
  /-- `range D₁.marking.map` is Cauchy in `map.source`. -/
  cauchy_source : D₁.orient.IsCauchyOn (range D₁.marking.map) map.source
  /-- `range D₂.marking.map` is Cauchy in `map.target`. -/
  cauchy_target : D₂.orient.IsCauchyOn (range D₂.marking.map) map.target

/-- Swap a common subdevelopment between `D₁` and `D₂`. -/
def CommonSubdev.symm
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    (C : CommonSubdev D₁ D₂) : CommonSubdev D₂ D₁ where
  map := C.map.symm
  isometry := C.isometry.inverse
  preserves_orient := C.preserves_orient.inverse C.isometry
  marking_sub := by
    rintro _ ⟨s, rfl⟩
    rw [← C.fixes_marking s]
    exact C.map.map_source (C.marking_sub (mem_range_self s))
  fixes_marking := fun s => by
    rw [← C.fixes_marking s]
    exact C.map.left_inv (C.marking_sub (mem_range_self s))
  fixes_normal := fun s => by
    have hs := C.marking_sub (mem_range_self s)
    have hinv_eq : (C.map.symm : D₂.M → D₁.M) ∘ (C.map : D₁.M → D₂.M) =ᶠ[𝓝 (D₁.marking.map s)] _root_.id :=
      Filter.mem_of_superset (C.map.open_source.mem_nhds hs) fun x hx => C.map.left_inv hx
    have hd_f := (C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
    have hd_g := (C.isometry.2.1.contMDiffAt (C.map.open_target.mem_nhds (C.map.map_source hs))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply (D₁.marking.map s) hd_g hd_f (D₁.marking.normal s)
    have hcast : ∀ {q₁ q₂ : D₂.M} (hq : q₁ = q₂) (w : TangentSpace 𝓘(ℝ, V) q₁),
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map.symm : D₂.M → D₁.M) q₁ w : V) =
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map.symm : D₂.M → D₁.M) q₂ (tangentSpaceCast 𝓘(ℝ, V) q₁ q₂ w) : V) := by
      rintro _ _ rfl _; rfl
    have hmf := congrArg (fun L : TangentSpace 𝓘(ℝ, V) (D₁.marking.map s) →L[ℝ] TangentSpace 𝓘(ℝ, V) (D₁.marking.map s) =>
      (L (D₁.marking.normal s) : V)) (hinv_eq.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)))
    have h1 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map.symm : D₂.M → D₁.M) (C.map (D₁.marking.map s))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map : D₁.M → D₂.M) (D₁.marking.map s) (D₁.marking.normal s)) : V) =
        (D₁.marking.normal s : V) := by
      rw [← hcomp]
      change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ((C.map.symm : D₂.M → D₁.M) ∘ (C.map : D₁.M → D₂.M))
        (D₁.marking.map s) (D₁.marking.normal s) : V) = _
      exact hmf.trans (by rw [mfderiv_id]; rfl)
    have hcast_n : ∀ {q₁ q₂ : D₂.M} (hq : q₁ = q₂) (w : TangentSpace 𝓘(ℝ, V) q₁) (w' : TangentSpace 𝓘(ℝ, V) q₂),
        (w : V) = (w' : V) → tangentSpaceCast 𝓘(ℝ, V) q₁ q₂ w = w' := by
      rintro _ _ rfl _ _ hw; exact hw
    have h2 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map.symm : D₂.M → D₁.M) (D₂.marking.map s) (D₂.marking.normal s) : V) =
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map.symm : D₂.M → D₁.M) (C.map (D₁.marking.map s))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map : D₁.M → D₂.M) (D₁.marking.map s) (D₁.marking.normal s)) : V) := by
      have h := hcast (C.fixes_marking s) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map : D₁.M → D₂.M) (D₁.marking.map s) (D₁.marking.normal s))
      rw [hcast_n (C.fixes_marking s) _ _ (C.fixes_normal s)] at h
      exact h.symm
    exact h2.trans h1
  cauchy_source := C.cauchy_target
  cauchy_target := C.cauchy_source

/-- **Overlap uniqueness:** any two common globally hyperbolic subdevelopments
agree identically on the intersection of their sources. -/
theorem CommonSubdev.eqOn_inter
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (C₁ C₂ : CommonSubdev D₁ D₂) :
    EqOn (C₁.map : D₁.M → D₂.M) (C₂.map : D₁.M → D₂.M) (C₁.map.source ∩ C₂.map.source) := by
  intro x hx
  let O := C₁.map.source ∩ C₂.map.source
  have oO : IsOpen O := C₁.map.open_source.inter C₂.map.open_source
  have : LocallyCompactSpace D₁.M := ChartedSpace.locallyCompactSpace V D₁.M
  have : SigmaCompactSpace D₁.M := inferInstance
  obtain ⟨F⟩ := CauchySplitting.exists_timelike_maximal_flow (T := D₁.orient)
  let γ := fun t => F.native.flow t x
  let J₀ := F.orbitDomain x
  have hcont₀ : ContinuousOn γ J₀ :=
    F.native.smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ht)
  have h0S : (0 : ℝ) ∈ J₀ ∩ γ ⁻¹' O := ⟨F.orbitDomain_zero x, by simpa [O, γ, F.native.initial] using hx⟩
  let S₀ := J₀ ∩ γ ⁻¹' O
  let J := connectedComponentIn S₀ 0
  have hJsub : J ⊆ S₀ := connectedComponentIn_subset _ _
  have hfree_univ : EndpointFreeOn γ J₀ univ := F.orbit_endpointFree D₁.stronglyCausal x
  obtain ⟨r, ⟨hrJ₀, hrA⟩, _⟩ := D₁.cauchy.2 J₀ ⟨0, F.orbitDomain_zero x⟩
    (F.orbitDomain_open x) (F.orbitDomain_ordConnected x) γ (F.orbit_timelike x)
    (fun _ _ => mem_univ _) hfree_univ
  let J₁ := connectedComponentIn (J₀ ∩ γ ⁻¹' C₁.map.source) 0
  let J₂ := connectedComponentIn (J₀ ∩ γ ⁻¹' C₂.map.source) 0
  have hhit_C (C : CommonSubdev D₁ D₂) (hxC : x ∈ C.map.source) :
      ∃ t ∈ connectedComponentIn (J₀ ∩ γ ⁻¹' C.map.source) 0, γ t ∈ range D₁.marking.map := by
    have h0C : (0 : ℝ) ∈ J₀ ∩ γ ⁻¹' C.map.source :=
      ⟨F.orbitDomain_zero x, by simpa [γ, F.native.initial] using hxC⟩
    have oJC : IsOpen (connectedComponentIn (J₀ ∩ γ ⁻¹' C.map.source) 0) :=
      (hcont₀.isOpen_inter_preimage (F.orbitDomain_open x) C.map.open_source).connectedComponentIn
    have hfreeC := endpointFreeOn_connectedComponentIn (F.orbitDomain_open x)
      (F.orbitDomain_ordConnected x) C.map.open_source (subset_univ _) hcont₀ hfree_univ h0C
    obtain ⟨t, ⟨htJ, htA⟩, _⟩ := C.cauchy_source.2 _ ⟨0, mem_connectedComponentIn h0C⟩
      oJC isPreconnected_connectedComponentIn.ordConnected γ
      ((F.orbit_timelike x).mono fun _ h => (connectedComponentIn_subset _ _ h).1)
      (fun _ h => (connectedComponentIn_subset _ _ h).2) hfreeC
    exact ⟨t, htJ, htA⟩
  obtain ⟨r₁, hr₁J, hr₁A⟩ := hhit_C C₁ hx.1
  obtain ⟨r₂, hr₂J, hr₂A⟩ := hhit_C C₂ hx.2
  have heq_r (t : ℝ) (htJ₀ : t ∈ J₀) (htA : γ t ∈ range D₁.marking.map) : t = r := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact D₁.achronal _ htA _ hrA (F.orbit_chronological htJ₀ hrJ₀ hlt)
    · exact D₁.achronal _ hrA _ htA (F.orbit_chronological hrJ₀ htJ₀ hgt)
  have h1eq : r₁ = r := heq_r r₁ (connectedComponentIn_subset _ _ hr₁J).1 hr₁A
  have h2eq : r₂ = r := heq_r r₂ (connectedComponentIn_subset _ _ hr₂J).1 hr₂A
  have hrJ : r ∈ J := by
    have hsub : J₁ ∩ J₂ ⊆ S₀ := fun t ht =>
      ⟨(connectedComponentIn_subset _ _ ht.1).1,
       (connectedComponentIn_subset _ _ ht.1).2,
       (connectedComponentIn_subset _ _ ht.2).2⟩
    have hconn : IsPreconnected (J₁ ∩ J₂) :=
      ((isPreconnected_connectedComponentIn.ordConnected).inter
        (isPreconnected_connectedComponentIn.ordConnected)).isPreconnected
    exact hconn.subset_connectedComponentIn
      ⟨mem_connectedComponentIn ⟨F.orbitDomain_zero x, by simpa [γ, F.native.initial] using hx.1⟩,
       mem_connectedComponentIn ⟨F.orbitDomain_zero x, by simpa [γ, F.native.initial] using hx.2⟩⟩
      hsub ⟨h1eq ▸ hr₁J, h2eq ▸ hr₂J⟩
  obtain ⟨s, hsr⟩ := hrA
  let U := connectedComponentIn O (D₁.marking.map s)
  have hsO : D₁.marking.map s ∈ O :=
    ⟨C₁.marking_sub (mem_range_self s), C₂.marking_sub (mem_range_self s)⟩
  have oU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    let c := chartAt V y
    have hyc : y ∈ c.source := mem_chart_source V y
    have hO_y : y ∈ O := connectedComponentIn_subset O _ hy
    have oT : IsOpen (c.target ∩ c.symm ⁻¹' O) :=
      c.continuousOn_invFun.isOpen_inter_preimage c.open_target oO
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 oT (c y) ⟨c.map_source hyc, by simpa [c.left_inv hyc] using hO_y⟩
    let W := c.source ∩ c ⁻¹' Metric.ball (c y) ε
    have oW : IsOpen W := c.continuousOn_toFun.isOpen_inter_preimage c.open_source Metric.isOpen_ball
    have hyW : y ∈ W := ⟨hyc, Metric.mem_ball_self hε⟩
    have hW_eq : W = c.symm '' Metric.ball (c y) ε := by
      ext z; constructor
      · intro hz; exact ⟨c z, hz.2, c.left_inv hz.1⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨c.map_target (hball hw).1, by simpa [c.right_inv (hball hw).1] using hw⟩
    have hW_conn : IsPreconnected W := by
      rw [hW_eq]
      exact (convex_ball (c y) ε).isPreconnected.image c.symm
        (c.continuousOn_invFun.mono fun _ hw => (hball hw).1)
    have hW_O : W ⊆ O := by
      rw [hW_eq]; rintro _ ⟨w, hw, rfl⟩; exact (hball hw).2
    have hW_U : W ⊆ U := fun z hz =>
      (isPreconnected_connectedComponentIn.union y hy hyW hW_conn).subset_connectedComponentIn
        (mem_union_left W (mem_connectedComponentIn hsO))
        (union_subset (connectedComponentIn_subset O _) hW_O)
        (mem_union_right U hz)
    exact Filter.mem_of_superset (oW.mem_nhds hyW) hW_U
  have pU : IsPreconnected U := isPreconnected_connectedComponentIn
  have hUsub : U ⊆ O := connectedComponentIn_subset _ _
  have hxU : x ∈ U := by
    have hγJ_sub : γ '' J ⊆ O := by rintro _ ⟨t, ht, rfl⟩; exact (hJsub ht).2
    have hγJ_conn : IsPreconnected (γ '' J) :=
      isPreconnected_connectedComponentIn.image γ (hcont₀.mono fun _ ht => (hJsub ht).1)
    have hx_mem : x ∈ γ '' J := ⟨0, mem_connectedComponentIn h0S, F.native.initial x⟩
    have hs_mem : D₁.marking.map s ∈ γ '' J := ⟨r, hrJ, hsr.symm⟩
    exact hγJ_conn.subset_connectedComponentIn hs_mem hγJ_sub hx_mem
  have heq_s : C₁.map (D₁.marking.map s) = C₂.map (D₁.marking.map s) :=
    (C₁.fixes_marking s).trans (C₂.fixes_marking s).symm
  have hds := mfderiv_eq_of_fixes_marking_normal hdim C₁.isometry C₂.isometry s
    (C₁.marking_sub (mem_range_self s)) (C₂.marking_sub (mem_range_self s))
    C₁.fixes_marking C₂.fixes_marking (C₁.fixes_normal s) (C₂.fixes_normal s)
  exact localIsometry_agrees_on_preconnected C₁.isometry C₂.isometry oU pU
    (fun _ hy => (hUsub hy).1) (fun _ hy => (hUsub hy).2)
    (mem_connectedComponentIn hsO) heq_s hds hxU

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem chron_of_futureTimelikeOn {M : Type*} [TopologicalSpace M]
    [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    {G : LorentzianMetric 𝓘(ℝ, V) M} {T : TimeOrientation G}
    {J : Set ℝ} {γ : ℝ → M} (oJ : IsOpen J) (ordJ : J.OrdConnected)
    (htim : T.IsFutureTimelikeCurveOn J γ)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hlt : s < t) :
    T.Chronological (γ s) (γ t) := by
  have hsm : ∀ r ∈ Icc s t, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ γ r := fun r hr =>
    htim.1.contMDiffAt (oJ.mem_nhds (ordJ.out hs ht hr))
  let c : SmoothCurvePiece 𝓘(ℝ, V) (γ s) (γ t) :=
    { start := s, finish := t, ordered := hlt, curve := γ
      start_eq := rfl, finish_eq := rfl, smooth := hsm }
  exact Relation.TransGen.single ⟨c, fun r hr => (hsm r hr).contMDiffWithinAt,
    fun r hr => htim.2 r (ordJ.out hs ht hr)⟩

/-- **Existence of the unique maximal common globally hyperbolic subdevelopment.**
Taking the union of all common subdevelopments yields a common subdevelopment
that extends every other one on its entire source. -/
theorem exists_maximal_common_subdev
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V} {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (hne : Nonempty (CommonSubdev D₁ D₂)) :
    ∃ M : CommonSubdev D₁ D₂,
      ∀ C : CommonSubdev D₁ D₂,
        C.map.source ⊆ M.map.source ∧
        C.map.target ⊆ M.map.target ∧
        EqOn (C.map : D₁.M → D₂.M) (M.map : D₁.M → D₂.M) C.map.source := by
  classical
  let Ω₁ : Set D₁.M := ⋃ C : CommonSubdev D₁ D₂, C.map.source
  let Ω₂ : Set D₂.M := ⋃ C : CommonSubdev D₁ D₂, C.map.target
  have oΩ₁ : IsOpen Ω₁ := isOpen_iUnion fun C => C.map.open_source
  have oΩ₂ : IsOpen Ω₂ := isOpen_iUnion fun C => C.map.open_target
  let C₀ : CommonSubdev D₁ D₂ := Classical.choice hne
  let toFun (x : D₁.M) : D₂.M :=
    if h : x ∈ Ω₁ then (Classical.choose (mem_iUnion.1 h)).map x else C₀.map x
  let invFun (y : D₂.M) : D₁.M :=
    if h : y ∈ Ω₂ then (Classical.choose (mem_iUnion.1 h)).map.symm y else C₀.map.symm y
  have hto_eq (C : CommonSubdev D₁ D₂) {x : D₁.M} (hx : x ∈ C.map.source) :
      toFun x = C.map x := by
    have hmem : x ∈ Ω₁ := mem_iUnion.2 ⟨C, hx⟩
    dsimp [toFun]
    rw [dite_eq_left hmem]
    exact CommonSubdev.eqOn_inter hdim (Classical.choose (mem_iUnion.1 hmem)) C
      ⟨Classical.choose_spec (mem_iUnion.1 hmem), hx⟩
  have hinv_eq (C : CommonSubdev D₁ D₂) {y : D₂.M} (hy : y ∈ C.map.target) :
      invFun y = C.map.symm y := by
    have hmem : y ∈ Ω₂ := mem_iUnion.2 ⟨C, hy⟩
    dsimp [invFun]
    rw [dite_eq_left hmem]
    let C' := Classical.choose (mem_iUnion.1 hmem)
    have hspec : y ∈ C'.map.target := Classical.choose_spec (mem_iUnion.1 hmem)
    exact CommonSubdev.eqOn_inter hdim C'.symm C.symm
      (show y ∈ C'.map.target ∧ y ∈ C.map.target from ⟨hspec, hy⟩)
  have hmap_src : ∀ x ∈ Ω₁, toFun x ∈ Ω₂ := fun x hx => by
    obtain ⟨C, hC⟩ := mem_iUnion.1 hx
    rw [hto_eq C hC]; exact mem_iUnion.2 ⟨C, C.map.map_source hC⟩
  have hmap_tgt : ∀ y ∈ Ω₂, invFun y ∈ Ω₁ := fun y hy => by
    obtain ⟨C, hC⟩ := mem_iUnion.1 hy
    rw [hinv_eq C hC]; exact mem_iUnion.2 ⟨C, C.map.map_target hC⟩
  have hleft : ∀ x ∈ Ω₁, invFun (toFun x) = x := fun x hx => by
    obtain ⟨C, hC⟩ := mem_iUnion.1 hx
    rw [hto_eq C hC, hinv_eq C (C.map.map_source hC), C.map.left_inv hC]
  have hright : ∀ y ∈ Ω₂, toFun (invFun y) = y := fun y hy => by
    obtain ⟨C, hC⟩ := mem_iUnion.1 hy
    rw [hinv_eq C hC, hto_eq C (C.map.map_target hC), C.map.right_inv hC]
  have hcont_to : ContinuousOn toFun Ω₁ := fun x hx => by
    obtain ⟨C, hC⟩ := mem_iUnion.1 hx
    have hev : toFun =ᶠ[𝓝 x] C.map :=
      Filter.mem_of_superset (C.map.open_source.mem_nhds hC) fun _ hz => hto_eq C hz
    exact ((C.map.continuousOn.continuousAt (C.map.open_source.mem_nhds hC)).congr
      hev.symm).continuousWithinAt
  have hcont_inv : ContinuousOn invFun Ω₂ := fun y hy => by
    obtain ⟨C, hC⟩ := mem_iUnion.1 hy
    have hev : invFun =ᶠ[𝓝 y] C.map.symm :=
      Filter.mem_of_superset (C.map.open_target.mem_nhds hC) fun _ hz => hinv_eq C hz
    exact ((C.map.symm.continuousOn.continuousAt (C.map.open_target.mem_nhds hC)).congr
      hev.symm).continuousWithinAt
  let ψ : OpenPartialHomeomorph D₁.M D₂.M :=
    { toFun := toFun
      invFun := invFun
      source := Ω₁
      target := Ω₂
      map_source' := hmap_src
      map_target' := hmap_tgt
      left_inv' := hleft
      right_inv' := hright
      open_source := oΩ₁
      open_target := oΩ₂
      continuousOn_toFun := hcont_to
      continuousOn_invFun := hcont_inv }
  have hψ_ev (C : CommonSubdev D₁ D₂) {x : D₁.M} (hx : x ∈ C.map.source) :
      (ψ : D₁.M → D₂.M) =ᶠ[𝓝 x] C.map :=
    Filter.mem_of_superset (C.map.open_source.mem_nhds hx) fun _ hz => hto_eq C hz
  have hψs_ev (C : CommonSubdev D₁ D₂) {y : D₂.M} (hy : y ∈ C.map.target) :
      (ψ.symm : D₂.M → D₁.M) =ᶠ[𝓝 y] C.map.symm :=
    Filter.mem_of_superset (C.map.open_target.mem_nhds hy) fun _ hz => hinv_eq C hz
  have hiso : D₁.metric.IsLocalIsometry D₂.metric ψ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨C, hC⟩ := mem_iUnion.1 hx
      exact ((C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds hC)).congr_of_eventuallyEq
        (hψ_ev C hC)).contMDiffWithinAt
    · intro y hy
      obtain ⟨C, hC⟩ := mem_iUnion.1 hy
      exact ((C.isometry.2.1.contMDiffAt (C.map.open_target.mem_nhds hC)).congr_of_eventuallyEq
        (hψs_ev C hC)).contMDiffWithinAt
    · intro x hx u v
      obtain ⟨C, hC⟩ := mem_iUnion.1 hx
      have hev := hψ_ev C hC
      rw [hev.mfderiv_eq]
      have hpt : ψ x = C.map x := hto_eq C hC
      have hcast : ∀ {q₁ q₂ : D₂.M} (hq : q₁ = q₂) (w₁ w₂ : TangentSpace 𝓘(ℝ, V) q₁),
          D₂.metric.form q₂ (tangentSpaceCast 𝓘(ℝ, V) q₁ q₂ w₁) (tangentSpaceCast 𝓘(ℝ, V) q₁ q₂ w₂) =
            D₂.metric.form q₁ w₁ w₂ := by
        rintro _ _ rfl _ _; rfl
      change D₂.metric.form (ψ x)
        (tangentSpaceCast 𝓘(ℝ, V) (C.map x) (ψ x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C.map x u))
        (tangentSpaceCast 𝓘(ℝ, V) (C.map x) (ψ x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C.map x v)) = D₁.metric.form x u v
      rw [hcast hpt.symm]
      exact C.isometry.2.2 x hC u v
  have horient : D₁.orient.Preserves D₂.orient ψ := by
    intro x hx
    obtain ⟨C, hC⟩ := mem_iUnion.1 hx
    have hev := hψ_ev C hC
    have hpt : ψ x = C.map x := hto_eq C hC
    have hpr := C.preserves_orient x hC
    rw [hev.mfderiv_eq]
    have hcast : ∀ {q₁ q₂ : D₂.M} (hq : q₁ = q₂) (w : TangentSpace 𝓘(ℝ, V) q₁),
        D₂.metric.form q₂ (D₂.orient.field q₂) (tangentSpaceCast 𝓘(ℝ, V) q₁ q₂ w) =
          D₂.metric.form q₁ (D₂.orient.field q₁) w := by
      rintro _ _ rfl _; rfl
    change D₂.metric.form (ψ x) (D₂.orient.field (ψ x))
      (tangentSpaceCast 𝓘(ℝ, V) (C.map x) (ψ x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C.map x (D₁.orient.field x))) < 0
    rw [hcast hpt.symm]
    exact hpr
  have hcauchy_src : D₁.orient.IsCauchyOn (range D₁.marking.map) Ω₁ := by
    refine ⟨C₀.marking_sub.trans (subset_iUnion (fun C : CommonSubdev D₁ D₂ => C.map.source) C₀), ?_⟩
    intro J hJne oJ ordJ γ htim hJsub hfree
    obtain ⟨t₀, ht₀⟩ := hJne
    obtain ⟨C, hC₀⟩ := mem_iUnion.1 (hJsub ht₀)
    have hcontJ : ContinuousOn γ J := htim.1.continuousOn
    let JC := connectedComponentIn (J ∩ γ ⁻¹' C.map.source) t₀
    have oJC : IsOpen JC := (hcontJ.isOpen_inter_preimage oJ C.map.open_source).connectedComponentIn
    have hfreeC := endpointFreeOn_connectedComponentIn oJ ordJ C.map.open_source
      (subset_iUnion (fun C' : CommonSubdev D₁ D₂ => C'.map.source) C) hcontJ hfree ⟨ht₀, hC₀⟩
    obtain ⟨r, ⟨hrJC, hrA⟩, _⟩ := C.cauchy_source.2 JC ⟨t₀, mem_connectedComponentIn ⟨ht₀, hC₀⟩⟩
      oJC isPreconnected_connectedComponentIn.ordConnected γ
      (htim.mono fun _ ht => (connectedComponentIn_subset _ _ ht).1)
      (fun _ ht => (connectedComponentIn_subset _ _ ht).2) hfreeC
    refine ⟨r, ⟨(connectedComponentIn_subset _ _ hrJC).1, hrA⟩, ?_⟩
    intro s ⟨hsJ, hsA⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact D₁.achronal _ hsA _ hrA (chron_of_futureTimelikeOn oJ ordJ htim hsJ (connectedComponentIn_subset _ _ hrJC).1 hlt)
    · exact D₁.achronal _ hrA _ hsA (chron_of_futureTimelikeOn oJ ordJ htim (connectedComponentIn_subset _ _ hrJC).1 hsJ hgt)
  have hcauchy_tgt : D₂.orient.IsCauchyOn (range D₂.marking.map) Ω₂ := by
    have hm₂ : range D₂.marking.map ⊆ C₀.map.target := by
      rintro _ ⟨s, rfl⟩; rw [← C₀.fixes_marking s]; exact C₀.map.map_source (C₀.marking_sub (mem_range_self s))
    refine ⟨hm₂.trans (subset_iUnion (fun C : CommonSubdev D₁ D₂ => C.map.target) C₀), ?_⟩
    intro J hJne oJ ordJ γ htim hJsub hfree
    obtain ⟨t₀, ht₀⟩ := hJne
    obtain ⟨C, hC₀⟩ := mem_iUnion.1 (hJsub ht₀)
    have hcontJ : ContinuousOn γ J := htim.1.continuousOn
    let JC := connectedComponentIn (J ∩ γ ⁻¹' C.map.target) t₀
    have oJC : IsOpen JC := (hcontJ.isOpen_inter_preimage oJ C.map.open_target).connectedComponentIn
    have hfreeC := endpointFreeOn_connectedComponentIn oJ ordJ C.map.open_target
      (subset_iUnion (fun C' : CommonSubdev D₁ D₂ => C'.map.target) C) hcontJ hfree ⟨ht₀, hC₀⟩
    obtain ⟨r, ⟨hrJC, hrA⟩, _⟩ := C.cauchy_target.2 JC ⟨t₀, mem_connectedComponentIn ⟨ht₀, hC₀⟩⟩
      oJC isPreconnected_connectedComponentIn.ordConnected γ
      (htim.mono fun _ ht => (connectedComponentIn_subset _ _ ht).1)
      (fun _ ht => (connectedComponentIn_subset _ _ ht).2) hfreeC
    refine ⟨r, ⟨(connectedComponentIn_subset _ _ hrJC).1, hrA⟩, ?_⟩
    intro s ⟨hsJ, hsA⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact D₂.achronal _ hsA _ hrA (chron_of_futureTimelikeOn oJ ordJ htim hsJ (connectedComponentIn_subset _ _ hrJC).1 hlt)
    · exact D₂.achronal _ hrA _ hsA (chron_of_futureTimelikeOn oJ ordJ htim (connectedComponentIn_subset _ _ hrJC).1 hsJ hgt)
  refine ⟨⟨ψ, hiso, horient,
    C₀.marking_sub.trans (subset_iUnion (fun C : CommonSubdev D₁ D₂ => C.map.source) C₀),
    fun s => (hto_eq C₀ (C₀.marking_sub (mem_range_self s))).trans (C₀.fixes_marking s),
    fun s => by
      have hs := C₀.marking_sub (mem_range_self s)
      have hev := hψ_ev C₀ hs
      have hpt : ψ (D₁.marking.map s) = C₀.map (D₁.marking.map s) := hto_eq C₀ hs
      rw [hev.mfderiv_eq]
      have hcast : ∀ {q₁ q₂ : D₂.M} (hq : q₁ = q₂) (w : TangentSpace 𝓘(ℝ, V) q₁),
          (tangentSpaceCast 𝓘(ℝ, V) q₁ q₂ w : V) = (w : V) := by
        rintro _ _ rfl _; rfl
      change (tangentSpaceCast 𝓘(ℝ, V) (C₀.map (D₁.marking.map s)) (ψ (D₁.marking.map s))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C₀.map (D₁.marking.map s) (D₁.marking.normal s)) : V) = (D₂.marking.normal s : V)
      rw [hcast hpt.symm]
      exact C₀.fixes_normal s,
    hcauchy_src, hcauchy_tgt⟩,
    fun C => ⟨subset_iUnion (fun C' : CommonSubdev D₁ D₂ => C'.map.source) C,
              subset_iUnion (fun C' : CommonSubdev D₁ D₂ => C'.map.target) C,
              fun _ hx => (hto_eq C hx).symm⟩⟩

end

end TruthMines.Core.Geometry.Lorentzian.MGHD
