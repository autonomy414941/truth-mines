module

public import TruthMines.Core.Geometry.Lorentzian.CauchySplitting.CauchySections
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.InitialData
public import TruthMines.Core.Geometry.Lorentzian.LocalIsometry
public import TruthMines.Core.Geometry.Lorentzian.CauchyIsometry
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import TruthMines.Core.Geometry.Lorentzian.MGHD.IsometryRigidity

/-!
# Globally hyperbolic vacuum Einstein developments

Core types and small-carrier transport for the Choquet-Bruhat--Geroch
maximal globally hyperbolic development (MGHD) theorem (1969), following
Ringström (*The Cauchy Problem in General Relativity*, Ch. 16) and
Sbierski (2016, *Ann. Henri Poincaré* 17:1671--1719).

All structures use the repository's native `LorentzianMetric`,
`IsVacuum`, `TimeOrientation`, `SpacelikeMarking`, `VacuumInitialData`,
`Achronal`, `IsCauchyOn`, `StronglyCausal`, and `causalDiamond`.
Every second-countable `T2` space injects into `Set ℕ : Type 0`, so every
development in any universe has a globally isometric copy in `Type 0`,
allowing Zorn's lemma to run without universe inflation.
-/

@[expose] public section
set_option autoImplicit false

open Set Bundle Filter
open scoped ContDiff Manifold Topology

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

noncomputable section

universe uM uX uS uV

variable {X : Type uX} {S : Type uS}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S]

/-- A smooth, connected, Hausdorff, second-countable, time-oriented,
globally hyperbolic vacuum Einstein development of intrinsic smooth
initial data `a : VacuumInitialData X S`, modeled on `V`. -/
structure GHDevelopment.{uM', uX', uS', uV'}
    {X : Type uX'} {S : Type uS'}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
    [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S]
    (a : VacuumInitialData X S)
    (V : Type uV') [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [FiniteDimensional ℝ V] where
  /-- Underlying spacetime manifold type. -/
  M : Type uM'
  [top : TopologicalSpace M]
  [charted : ChartedSpace V M]
  [manifold : IsManifold 𝓘(ℝ, V) ∞ M]
  [t2 : T2Space M]
  [secondCountable : SecondCountableTopology M]
  [connected : ConnectedSpace M]
  /-- Smooth index-one Lorentzian metric on `M`. -/
  metric : LorentzianMetric 𝓘(ℝ, V) M
  /-- Vacuum Einstein equation `Ric = 0` for the native Levi-Civita connection. -/
  vacuum : metric.IsVacuum
  /-- Continuous timelike time orientation. -/
  orient : TimeOrientation metric
  /-- Smooth embedded spacelike marking of the initial manifold `S`. -/
  marking : SpacelikeMarking metric X S
  /-- The chosen unit normal on the marking is future-directed. -/
  future_normal :
    ∀ s : S, metric.form (marking.map s) (orient.field (marking.map s)) (marking.normal s) < 0
  /-- Induced Riemannian metric on the marking matches `a.metric`. -/
  first_form :
    ∀ (s : S) (u v : TangentSpace 𝓘(ℝ, X) s),
      metric.sliceFlat 𝓘(ℝ, X) marking.map s u v = a.metric.form s u v
  /-- Induced second fundamental form on the marking matches `a.second`. -/
  second_form : marking.HasSecondForm a.second
  /-- The marked hypersurface is achronal in `M`. -/
  achronal : CauchySplitting.Achronal orient (range marking.map)
  /-- The marked hypersurface is Cauchy in `M` (Fewster--Verch smooth timelike convention). -/
  cauchy : orient.IsCauchyOn (range marking.map) univ
  /-- Strong causality of `(M, metric, orient)`. -/
  stronglyCausal : orient.StronglyCausal
  /-- Compactness of every causal diamond `J⁺(p) ∩ J⁻(q)`. -/
  compactDiamonds : ∀ p q : M, IsCompact (orient.causalDiamond p q)

attribute [instance] GHDevelopment.top GHDevelopment.charted GHDevelopment.manifold
  GHDevelopment.t2 GHDevelopment.secondCountable GHDevelopment.connected

variable {a : VacuumInitialData X S}
  {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]

/-- Every globally hyperbolic development of a nonempty initial manifold is nonempty. -/
theorem GHDevelopment.nonempty [Nonempty S] (D : GHDevelopment.{uM, uX, uS, uV} a V) :
    Nonempty D.M :=
  ⟨D.marking.map (Classical.choice ‹Nonempty S›)⟩

/-- Convert a smooth open embedding `ι : α → β` into the corresponding
`OpenPartialHomeomorph` with source `univ` and target `range ι`. -/
def openPartialHomeomorphOfOpenEmbedding {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [Nonempty α]
    {ι : α → β} (hι : Topology.IsOpenEmbedding ι) : OpenPartialHomeomorph α β := by
  classical
  exact {
    toFun := ι
    invFun := fun y => if h : y ∈ range ι then hι.toHomeomorph.symm ⟨y, h⟩ else Classical.arbitrary α
    source := univ
    target := range ι
    map_source' := fun x _ => mem_range_self x
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun x _ => by
      simp only [mem_range_self, ↓reduceDIte]
      exact hι.toHomeomorph.symm_apply_apply x
    right_inv' := fun y hy => by
      simp only [hy, ↓reduceDIte]
      exact congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨y, hy⟩)
    open_source := isOpen_univ
    open_target := hι.isOpen_range
    continuousOn_toFun := hι.continuous.continuousOn
    continuousOn_invFun := by
      have hcont : Continuous (fun y : range ι => hι.toHomeomorph.symm y) :=
        hι.toHomeomorph.symm.continuous
      rw [continuousOn_iff_continuous_domRestrict]
      exact hcont.congr fun ⟨y, hy⟩ => by
        change hι.toHomeomorph.symm ⟨y, hy⟩ = if h : y ∈ range ι then hι.toHomeomorph.symm ⟨y, h⟩ else Classical.arbitrary α
        simp only [hy, ↓reduceDIte]
  }

@[simp]
theorem openPartialHomeomorphOfOpenEmbedding_source {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [Nonempty α]
    {ι : α → β} (hι : Topology.IsOpenEmbedding ι) :
    (openPartialHomeomorphOfOpenEmbedding hι).source = univ := rfl

@[simp]
theorem openPartialHomeomorphOfOpenEmbedding_target {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [Nonempty α]
    {ι : α → β} (hι : Topology.IsOpenEmbedding ι) :
    (openPartialHomeomorphOfOpenEmbedding hι).target = range ι := rfl

@[simp]
theorem openPartialHomeomorphOfOpenEmbedding_apply {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [Nonempty α]
    {ι : α → β} (hι : Topology.IsOpenEmbedding ι) (x : α) :
    openPartialHomeomorphOfOpenEmbedding hι x = ι x := rfl

/-- A smooth time-orientation-preserving isometric open embedding between
globally hyperbolic developments fixing the marked hypersurface and its normal. -/
structure IsCauchyFixingEmbedding.{uM₁, uM₂} (D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V) (D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V)
    (ι : D₁.M → D₂.M) : Prop where
  /-- `ι` is a topological open embedding (hence injective, continuous, and open). -/
  openEmbedding : Topology.IsOpenEmbedding ι
  /-- `ι` is a smooth Lorentzian local isometry onto its open image. -/
  isometry : D₁.metric.IsLocalIsometry D₂.metric (openPartialHomeomorphOfOpenEmbedding openEmbedding)
  /-- `ι` preserves the future timelike cone everywhere. -/
  preserves_orient :
    D₁.orient.Preserves D₂.orient (openPartialHomeomorphOfOpenEmbedding openEmbedding)
  /-- `ι` fixes every point of the marked initial hypersurface. -/
  fixes_marking : ∀ s : S, ι (D₁.marking.map s) = D₂.marking.map s
  /-- `ι` maps the chosen unit future normal of `D₁` to that of `D₂`. -/
  fixes_normal :
    ∀ s : S, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι (D₁.marking.map s) (D₁.marking.normal s) =
      (D₂.marking.normal s : V)

/-- A global Cauchy-fixing time-oriented isometry (surjective embedding). -/
def IsCauchyFixingIsometry.{uM₁, uM₂} (D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V) (D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V)
    (ι : D₁.M → D₂.M) : Prop :=
  IsCauchyFixingEmbedding D₁ D₂ ι ∧ Function.Surjective ι

/-- A globally hyperbolic development `D` is maximal (across all carrier universes)
if every Cauchy-fixing time-oriented isometric open embedding out of `D` is surjective. -/
def IsMaximalDevelopment.{uT, uM₁} (D : GHDevelopment.{uM₁, uX, uS, uV} a V) : Prop :=
  ∀ (D' : GHDevelopment.{uT, uX, uS, uV} a V) (ι : D.M → D'.M),
    IsCauchyFixingEmbedding D D' ι → Function.Surjective ι

/-- The identity map is a Cauchy-fixing isometric embedding. -/
theorem IsCauchyFixingEmbedding.id (D : GHDevelopment.{uM, uX, uS, uV} a V) :
    IsCauchyFixingEmbedding D D _root_.id where
  openEmbedding := Topology.IsOpenEmbedding.id
  isometry := by
    refine ⟨contMDiff_id.contMDiffOn, ?_, ?_⟩
    · have heq : ((openPartialHomeomorphOfOpenEmbedding Topology.IsOpenEmbedding.id).symm :
          D.M → D.M) = _root_.id := by
        ext x
        exact (openPartialHomeomorphOfOpenEmbedding Topology.IsOpenEmbedding.id).left_inv (mem_univ x)
      rw [heq]; exact contMDiff_id.contMDiffOn
    · intro x _ v w
      change D.metric.form x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) _root_.id x v)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) _root_.id x w) = D.metric.form x v w
      simp [mfderiv_id]
  preserves_orient := by
    intro x _
    change D.metric.form x (D.orient.field x)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) _root_.id x (D.orient.field x)) < 0
    simpa [mfderiv_id] using D.orient.timelike x
  fixes_marking := fun _ => rfl
  fixes_normal := fun s => by simp [mfderiv_id]

/-- Composition of Cauchy-fixing isometric embeddings. -/
theorem IsCauchyFixingEmbedding.comp.{uM₁, uM₂, uM₃}
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V}
    {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {D₃ : GHDevelopment.{uM₃, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} {κ : D₂.M → D₃.M}
    (hι : IsCauchyFixingEmbedding D₁ D₂ ι) (hκ : IsCauchyFixingEmbedding D₂ D₃ κ) :
    IsCauchyFixingEmbedding D₁ D₃ (κ ∘ ι) where
  openEmbedding := hκ.openEmbedding.comp hι.openEmbedding
  isometry := by
    let e₁ := openPartialHomeomorphOfOpenEmbedding hι.openEmbedding
    let e₂ := openPartialHomeomorphOfOpenEmbedding hκ.openEmbedding
    let e₁₂ := openPartialHomeomorphOfOpenEmbedding (hκ.openEmbedding.comp hι.openEmbedding)
    have hsm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (e₁₂ : D₁.M → D₃.M) e₁₂.source := by
      have : (e₁₂ : D₁.M → D₃.M) = (e₂ : D₂.M → D₃.M) ∘ (e₁ : D₁.M → D₂.M) := rfl
      rw [this]
      exact hκ.isometry.1.comp hι.isometry.1 (fun _ _ => by simp)
    have hsm_symm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (e₁₂.symm : D₃.M → D₁.M) e₁₂.target := by
      have heq : EqOn (e₁₂.symm : D₃.M → D₁.M) ((e₁.symm : D₂.M → D₁.M) ∘ (e₂.symm : D₃.M → D₂.M))
          e₁₂.target := by
        intro z hz
        rw [openPartialHomeomorphOfOpenEmbedding_target] at hz
        obtain ⟨x, rfl⟩ := hz
        have h1 : e₁₂.symm (κ (ι x)) = x := e₁₂.left_inv (by simp [e₁₂])
        have h2 : e₂.symm (κ (ι x)) = ι x := e₂.left_inv (mem_univ (ι x))
        have h3 : e₁.symm (ι x) = x := e₁.left_inv (mem_univ x)
        exact h1.trans (h3.symm.trans (congrArg e₁.symm h2.symm))
      have hmaps : MapsTo (e₂.symm : D₃.M → D₂.M) e₁₂.target e₁.target := by
        intro z hz
        rw [openPartialHomeomorphOfOpenEmbedding_target] at hz
        obtain ⟨x, rfl⟩ := hz
        change e₂.symm (κ (ι x)) ∈ e₁.target
        have h2 : e₂.symm (κ (ι x)) = ι x := e₂.left_inv (mem_univ (ι x))
        rw [h2, openPartialHomeomorphOfOpenEmbedding_target]
        exact mem_range_self x
      have hsub : e₁₂.target ⊆ e₂.target := by
        intro z hz
        rw [openPartialHomeomorphOfOpenEmbedding_target] at hz ⊢
        obtain ⟨x, rfl⟩ := hz
        exact mem_range_self (ι x)
      exact (hι.isometry.2.1.comp (hκ.isometry.2.1.mono hsub) hmaps).congr heq
    refine ⟨hsm, hsm_symm, ?_⟩
    intro x _ v w
    have dι : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) ι x :=
      (hι.isometry.1.contMDiffAt (by simp)).mdifferentiableAt (by simp)
    have dκ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) κ (ι x) :=
      (hκ.isometry.1.contMDiffAt (by simp)).mdifferentiableAt (by simp)
    have hch (u : TangentSpace 𝓘(ℝ, V) x) :
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (κ ∘ ι) x u =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) κ (ι x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι x u) :=
      mfderiv_comp_apply x dκ dι u
    change D₃.metric.form (κ (ι x)) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (κ ∘ ι) x v)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (κ ∘ ι) x w) = D₁.metric.form x v w
    rw [hch v, hch w]
    exact (hκ.isometry.2.2 (ι x) (by simp) _ _).trans (hι.isometry.2.2 x (by simp) v w)
  preserves_orient := by
    intro x _
    let e₁ := openPartialHomeomorphOfOpenEmbedding hι.openEmbedding
    let e₂ := openPartialHomeomorphOfOpenEmbedding hκ.openEmbedding
    have dι : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) ι x :=
      (hι.isometry.1.contMDiffAt (by simp)).mdifferentiableAt (by simp)
    have dκ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) κ (ι x) :=
      (hκ.isometry.1.contMDiffAt (by simp)).mdifferentiableAt (by simp)
    have hch : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (κ ∘ ι) x (D₁.orient.field x) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) κ (ι x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι x (D₁.orient.field x)) :=
      mfderiv_comp_apply x dκ dι (D₁.orient.field x)
    change D₃.metric.form (κ (ι x)) (D₃.orient.field (κ (ι x)))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (κ ∘ ι) x (D₁.orient.field x)) < 0
    rw [hch]
    have h1 := hι.preserves_orient x (by simp)
    have h2 := hκ.preserves_orient (ι x) (by simp)
    have ht1 : D₂.metric.form (ι x)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι x (D₁.orient.field x))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι x (D₁.orient.field x)) < 0 :=
      (hι.isometry.2.2 x (by simp) _ _).trans_lt (D₁.orient.timelike x)
    have htt : D₃.metric.form (κ (ι x))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) κ (ι x) (D₂.orient.field (ι x)))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) κ (ι x) (D₂.orient.field (ι x))) < 0 :=
      (hκ.isometry.2.2 (ι x) (by simp) _ _).trans_lt (D₂.orient.timelike (ι x))
    have htv : D₃.metric.form (κ (ι x))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) κ (ι x) (D₂.orient.field (ι x)))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) κ (ι x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι x (D₁.orient.field x))) < 0 :=
      (hκ.isometry.2.2 (ι x) (by simp) _ _).trans_lt h1
    have hvv : D₃.metric.form (κ (ι x))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) κ (ι x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι x (D₁.orient.field x)))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) κ (ι x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι x (D₁.orient.field x))) < 0 :=
      (hκ.isometry.2.2 (ι x) (by simp) _ _).trans_lt ht1
    have hts : D₃.metric.form (κ (ι x))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) κ (ι x) (D₂.orient.field (ι x)))
        (D₃.orient.field (κ (ι x))) < 0 :=
      (D₃.metric.symmetric _ _ _).trans_lt h2
    have hnz : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) κ (ι x)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι x (D₁.orient.field x)) ≠ 0 := by
      intro z; simp [z] at hvv
    exact D₃.metric.pair_neg_of_future htt (D₃.orient.timelike (κ (ι x))) hts ⟨hvv.le, htv.le⟩ hnz
  fixes_marking := fun s => by simp [hι.fixes_marking s, hκ.fixes_marking s]
  fixes_normal := fun s => by
    have dι : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) ι (D₁.marking.map s) :=
      (hι.isometry.1.contMDiffAt (by simp)).mdifferentiableAt (by simp)
    have dκ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) κ (ι (D₁.marking.map s)) :=
      (hκ.isometry.1.contMDiffAt (by simp)).mdifferentiableAt (by simp)
    have hch := mfderiv_comp_apply (D₁.marking.map s) dκ dι (D₁.marking.normal s)
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (κ ∘ ι) (D₁.marking.map s) (D₁.marking.normal s) =
      (D₃.marking.normal s : V)
    rw [hch, hι.fixes_normal s, hι.fixes_marking s, hκ.fixes_normal s]

/-- Any second-countable `T2` space injects into `Set ℕ : Type 0`. -/
theorem exists_inj_set_nat (α : Type*) [TopologicalSpace α] [T2Space α]
    [SecondCountableTopology α] : ∃ f : α → Set ℕ, Function.Injective f := by
  obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis α
  have : Countable B := hB_count.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat B
  refine ⟨fun x => {n : ℕ | ∃ b : B, e b = n ∧ x ∈ (b : Set α)}, ?_⟩
  intro x y hxy
  by_contra hne
  obtain ⟨U, W, hU, hW, hxU, hyW, hdisj⟩ := t2_separation hne
  obtain ⟨b, hbB, hxb, hbU⟩ := hB_basis.mem_nhds_iff.mp (hU.mem_nhds hxU)
  have hmem : e ⟨b, hbB⟩ ∈ (fun z => {n : ℕ | ∃ c : B, e c = n ∧ z ∈ (c : Set α)}) x :=
    ⟨⟨b, hbB⟩, rfl, hxb⟩
  rw [hxy] at hmem
  obtain ⟨c, hce, hyc⟩ := hmem
  have hcb : (c : Set α) = b := congrArg Subtype.val (he hce)
  have hyb : y ∈ b := by rwa [← hcb]
  exact Set.disjoint_left.mp hdisj (hbU hyb) hyW

/-- Transport a globally hyperbolic development in any universe to an isometric
copy in `Type 0` (whose carrier is a subset of `Set ℕ`). -/
theorem GHDevelopment.exists_small_copy (D : GHDevelopment.{uM, uX, uS, uV} a V) :
    ∃ D₀ : GHDevelopment.{0, uX, uS, uV} a V, ∃ ι : D.M → D₀.M, IsCauchyFixingIsometry D D₀ ι := by
  obtain ⟨f, hf⟩ := exists_inj_set_nat D.M
  let M₀ : Type 0 := range f
  let e : D.M ≃ M₀ := Equiv.ofInjective f hf
  let top₀ : TopologicalSpace M₀ := TopologicalSpace.induced e.symm D.top
  let he : D.M ≃ₜ M₀ :=
    { toEquiv := e
      continuous_toFun := continuous_induced_rng.mpr (by simpa using continuous_id)
      continuous_invFun := continuous_induced_dom }
  let chart₀ : ChartedSpace V M₀ :=
    { atlas := (fun c => he.symm.toOpenPartialHomeomorph.trans c) '' atlas V D.M
      chartAt := fun y => he.symm.toOpenPartialHomeomorph.trans (chartAt V (he.symm y))
      mem_chart_source := fun y => ⟨mem_univ y, mem_chart_source V (he.symm y)⟩
      chart_mem_atlas := fun y => ⟨chartAt V (he.symm y), chart_mem_atlas V (he.symm y), rfl⟩ }
  have hg₀ : HasGroupoid M₀ (contDiffGroupoid ∞ 𝓘(ℝ, V)) := by
    refine ⟨?_⟩
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    change (he.symm.toOpenPartialHomeomorph.trans c).symm.trans
      (he.symm.toOpenPartialHomeomorph.trans d) ∈ contDiffGroupoid ∞ 𝓘(ℝ, V)
    have : HasGroupoid D.M (contDiffGroupoid ∞ 𝓘(ℝ, V)) := D.manifold.toHasGroupoid
    have hcomp := HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, V)) hc hd
    have heq : (he.symm.toOpenPartialHomeomorph.trans c).symm.trans
        (he.symm.toOpenPartialHomeomorph.trans d) = c.symm.trans d := by
      refine OpenPartialHomeomorph.ext _ _ (fun z => ?_) (fun z => ?_) ?_
      · change d (he.symm (he (c.symm z))) = d (c.symm z); simp
      · change c (he.symm (he (d.symm z))) = c (d.symm z); simp
      · ext z; simp
    rw [heq]; exact hcomp
  have man₀ : IsManifold 𝓘(ℝ, V) ∞ M₀ := ⟨⟩
  have t2₀ : T2Space M₀ :=
    ⟨fun x y hne => by
      obtain ⟨U, W, hU, hW, hx, hy, hdisj⟩ := t2_separation (he.symm.injective.ne hne)
      exact ⟨he.symm ⁻¹' U, he.symm ⁻¹' W, hU.preimage he.symm.continuous,
        hW.preimage he.symm.continuous, hx, hy, hdisj.preimage he.symm⟩⟩
  have sc₀ : SecondCountableTopology M₀ := he.symm.isInducing.secondCountableTopology
  have conn₀ : ConnectedSpace M₀ :=
    { isPreconnected_univ := by
        simpa [he.surjective.range_eq] using isPreconnected_univ.image he he.continuous.continuousOn
      toNonempty := Nonempty.map he inferInstance }
  have hhe_sm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (he : D.M → M₀) := by
    rw [contMDiff_iff]
    refine ⟨he.continuous, fun x y => ?_⟩
    have hcd := (contMDiff_iff.1 (contMDiff_id (I := 𝓘(ℝ, V)) (M := D.M) (n := ∞))).2 x (he.symm y)
    have heq_s : (extChartAt 𝓘(ℝ, V) x).target ∩
          (extChartAt 𝓘(ℝ, V) x).symm ⁻¹' (he ⁻¹' (extChartAt 𝓘(ℝ, V) y).source) =
        (extChartAt 𝓘(ℝ, V) x).target ∩
          (extChartAt 𝓘(ℝ, V) x).symm ⁻¹' (id ⁻¹' (extChartAt 𝓘(ℝ, V) (he.symm y)).source) := by
      ext w
      simp only [extChartAt_source, extChartAt_target, mem_inter_iff, mem_preimage, id_eq]
      exact and_congr_right fun _ => by
        show he ((extChartAt 𝓘(ℝ, V) x).symm w) ∈ (he.symm.toOpenPartialHomeomorph.trans (chartAt V (he.symm y))).source ↔ _
        simp
    rw [heq_s]
    exact hcd.congr fun w _ => by
      change chartAt V (he.symm y) (he.symm (he ((chartAt V x).symm w))) =
        chartAt V (he.symm y) ((chartAt V x).symm w)
      simp
  have hhes_sm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (he.symm : M₀ → D.M) := by
    rw [contMDiff_iff]
    refine ⟨he.symm.continuous, fun y x => ?_⟩
    have hcd := (contMDiff_iff.1 (contMDiff_id (I := 𝓘(ℝ, V)) (M := D.M) (n := ∞))).2 (he.symm y) x
    have heq_s : (extChartAt 𝓘(ℝ, V) y).target ∩
          (extChartAt 𝓘(ℝ, V) y).symm ⁻¹' (he.symm ⁻¹' (extChartAt 𝓘(ℝ, V) x).source) =
        (extChartAt 𝓘(ℝ, V) (he.symm y)).target ∩
          (extChartAt 𝓘(ℝ, V) (he.symm y)).symm ⁻¹' (id ⁻¹' (extChartAt 𝓘(ℝ, V) x).source) := by
      ext w
      simp only [extChartAt_source, extChartAt_target, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, range_id, mem_univ, and_true, Function.comp_apply, id_eq,
        mem_inter_iff, mem_preimage]
      show (w ∈ (he.symm.toOpenPartialHomeomorph.trans (chartAt V (he.symm y))).target ∧
          he.symm ((he.symm.toOpenPartialHomeomorph.trans (chartAt V (he.symm y))).symm w) ∈ (chartAt V x).source) ↔
        (w ∈ (chartAt V (he.symm y)).target ∧ (chartAt V (he.symm y)).symm w ∈ (chartAt V x).source)
      simp
    rw [heq_s]
    exact hcd.congr fun w _ => by
      change chartAt V x (he.symm (he ((chartAt V (he.symm y)).symm w))) =
        chartAt V x ((chartAt V (he.symm y)).symm w)
      simp
  have hmfs : ∀ (y : M₀) (v : TangentSpace 𝓘(ℝ, V) y),
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (he.symm : M₀ → D.M) y v = v := by
    intro y v
    have hmd := hhes_sm.mdifferentiableAt (x := y) (by simp)
    rw [mfderiv, ite_eq_left hmd]
    have hev : (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) y (he.symm : M₀ → D.M)) =ᶠ[𝓝 (chartAt V (he.symm y) (he.symm y))] id :=
      Filter.mem_of_superset ((chartAt V (he.symm y)).open_target.mem_nhds
        ((chartAt V (he.symm y)).map_source (mem_chart_source V (he.symm y)))) fun w hw => by
        change chartAt V (he.symm y) (he.symm (he ((chartAt V (he.symm y)).symm w))) = w
        simp [(chartAt V (he.symm y)).right_inv hw]
    have hfd : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) y (he.symm : M₀ → D.M))
        (range (𝓘(ℝ, V))) (extChartAt 𝓘(ℝ, V) y y) = ContinuousLinearMap.id ℝ V := by
      rw [show range (𝓘(ℝ, V) : V → V) = univ from range_id, fderivWithin_univ]
      change fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) y (he.symm : M₀ → D.M)) (chartAt V (he.symm y) (he.symm y)) = _
      rw [hev.fderiv_eq, fderiv_id]
    exact congrArg (fun L => L v) hfd
  have hmf : ∀ (x : D.M) (v : TangentSpace 𝓘(ℝ, V) x),
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀) x v = v := by
    intro x v
    have hmd := hhe_sm.mdifferentiableAt (x := x) (by simp)
    rw [mfderiv, ite_eq_left hmd]
    have hev : (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) x (he : D.M → M₀)) =ᶠ[𝓝 (chartAt V x x)] id :=
      Filter.mem_of_superset ((chartAt V x).open_target.mem_nhds
        ((chartAt V x).map_source (mem_chart_source V x))) fun w hw => by
        change chartAt V (he.symm (he x)) (he.symm (he ((chartAt V x).symm w))) = w
        simp [(chartAt V x).right_inv hw]
    have hfd : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) x (he : D.M → M₀))
        (range (𝓘(ℝ, V))) (extChartAt 𝓘(ℝ, V) x x) = ContinuousLinearMap.id ℝ V := by
      rw [show range (𝓘(ℝ, V) : V → V) = univ from range_id, fderivWithin_univ]
      change fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) x (he : D.M → M₀)) (chartAt V x x) = _
      rw [hev.fderiv_eq, fderiv_id]
    exact congrArg (fun L => L v) hfd
  let heD : Diffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) D.M M₀ ∞ :=
    { toEquiv := e
      contMDiff_toFun := hhe_sm
      contMDiff_invFun := hhes_sm }
  have hpull_chart : ∀ (c : OpenPartialHomeomorph M₀ V), c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ M₀ →
      he.toOpenPartialHomeomorph.trans c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ D.M := by
    intro c hc
    let c' : OpenPartialHomeomorph D.M V := he.toOpenPartialHomeomorph.trans c
    rw [IsManifold.mem_maximalAtlas_iff] at hc ⊢
    intro d hd
    have h1 := hc (he.symm.toOpenPartialHomeomorph.trans d) ⟨d, hd, rfl⟩
    have heq_1 : c'.symm.trans d = c.symm.trans (he.symm.toOpenPartialHomeomorph.trans d) := by
      refine OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) ?_
      ext z; simp [c']
    have heq_2 : d.symm.trans c' = (he.symm.toOpenPartialHomeomorph.trans d).symm.trans c := by
      refine OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) ?_
      ext z; simp [c']
    rw [heq_1, heq_2]; exact h1
  have hpull_field : ∀ (c : OpenPartialHomeomorph M₀ V), c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ M₀ →
      ∀ u : V, ∀ q ∈ c.source,
        AtlasChart.field c u q = AtlasChart.field (he.toOpenPartialHomeomorph.trans c) u (he.symm q) := by
    intro c hc u q hq
    let c' : OpenPartialHomeomorph D.M V := he.toOpenPartialHomeomorph.trans c
    have hc' : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ D.M := hpull_chart c hc
    have hq' : he.symm q ∈ c'.source := ⟨mem_univ _, by simpa using hq⟩
    have hmd_c := (contMDiffAt_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp)
    have hmd_he := hhe_sm.mdifferentiableAt (x := he.symm q) (by simp)
    have hmf_eq (v : V) :
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' (he.symm q) v = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c q v := by
      have hch := mfderiv_comp_apply (he.symm q) (by rwa [he.apply_symm_apply]) hmd_he v
      have h2 := hmf (he.symm q) v
      have h3 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (c ∘ he) (he.symm q) v =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀) (he.symm q) v) := by
        rw [he.apply_symm_apply] at hch; exact hch
      exact h3.trans (congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c q) h2)
    have hpush_c := AtlasChart.push_field c hc u hq
    have hpush_c' := AtlasChart.push_field c' hc' u hq'
    exact (AtlasChart.deriv_invertible c' hc' hq').injective
      ((hmf_eq (AtlasChart.field c u q)).trans (hpush_c.trans hpush_c'.symm))
  let G₀ : LorentzianMetric 𝓘(ℝ, V) M₀ :=
    { form := fun y => D.metric.form (he.symm y)
      smooth_form := AtlasChart.bilinearSection_smooth_of_fields (fun y => D.metric.form (he.symm y))
        fun c hc y hy u v => by
          let c' : OpenPartialHomeomorph D.M V := he.toOpenPartialHomeomorph.trans c
          have hc' : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ D.M := hpull_chart c hc
          have hy' : he.symm y ∈ c'.source := by simp [c', hy]
          have hev : (fun q => D.metric.form (he.symm q) (AtlasChart.field c u q) (AtlasChart.field c v q)) =ᶠ[𝓝 y]
              (fun x => D.metric.form x (AtlasChart.field c' u x) (AtlasChart.field c' v x)) ∘ he.symm :=
            Filter.mem_of_superset (c.open_source.mem_nhds hy) fun q hq => by
              change D.metric.form (he.symm q) (AtlasChart.field c u q) (AtlasChart.field c v q) =
                D.metric.form (he.symm q) (AtlasChart.field c' u (he.symm q)) (AtlasChart.field c' v (he.symm q))
              rw [hpull_field c hc u q hq, hpull_field c hc v q hq]
          exact ((AtlasChart.metricField_smooth D.metric.toPseudoRiemannianMetric c' hc' hy' u v).comp y
            hhes_sm.contMDiffAt).congr_of_eventuallyEq hev
      symmetric := fun y u v => D.metric.symmetric (he.symm y) u v
      nondegenerate := fun y => D.metric.nondegenerate (he.symm y)
      index_one := fun y => D.metric.index_one (he.symm y) }
  let eH : OpenPartialHomeomorph D.M M₀ := openPartialHomeomorphOfOpenEmbedding he.isOpenEmbedding
  have hIso : D.metric.IsLocalIsometry G₀ eH := by
    refine ⟨hhe_sm.contMDiffOn, ?_, ?_⟩
    · intro y hy
      rw [openPartialHomeomorphOfOpenEmbedding_target] at hy
      have hev : (eH.symm : M₀ → D.M) =ᶠ[𝓝 y] he.symm :=
        Filter.mem_of_superset (he.isOpenEmbedding.isOpen_range.mem_nhds hy) fun z hz => by
          obtain ⟨x, rfl⟩ := hz
          exact eH.left_inv (mem_univ x) |> fun h => h.trans (he.symm_apply_apply x).symm
      exact (hhes_sm.contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt
    · intro x _ v w
      change D.metric.form (he.symm (he x))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀) x v)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀) x w) = D.metric.form x v w
      rw [hmf, hmf, he.symm_apply_apply]
  let T₀ : TimeOrientation G₀ :=
    { field := fun y => D.orient.field (he.symm y)
      continuous := by
        have htm : Continuous (tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀)) :=
          hhe_sm.continuous_tangentMap (by simp)
        have h := htm.comp (D.orient.continuous.comp he.symm.continuous)
        have heq : (fun y : M₀ => TotalSpace.mk' V y (D.orient.field (he.symm y))) =
            tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀) ∘
              (fun x : D.M => TotalSpace.mk' V x (D.orient.field x)) ∘ he.symm := by
          funext y
          exact TotalSpace.ext (he.apply_symm_apply y).symm
            (heq_of_eq (hmf (he.symm y) (D.orient.field (he.symm y))).symm)
        rw [heq]; exact h
      timelike := fun y => D.orient.timelike (he.symm y) }
  have hOr : D.orient.Preserves T₀ eH := by
    intro x _
    change D.metric.form (he.symm (he x)) (D.orient.field (he.symm (he x)))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀) x (D.orient.field x)) < 0
    rw [hmf, he.symm_apply_apply]; exact D.orient.timelike x
  have hvac₀ : G₀.IsVacuum :=
    isVacuum_of_isometry hIso.inverse (by rw [OpenPartialHomeomorph.symm_source, openPartialHomeomorphOfOpenEmbedding_target]; exact he.surjective.range_eq) D.vacuum
  let m₀ : SpacelikeMarking G₀ X S :=
    { map := he ∘ D.marking.map
      embedded := ⟨D.marking.embedded.isImmersion.comp_diffeomorph heD,
        he.isEmbedding.comp D.marking.embedded.isEmbedding⟩
      normal := fun s => D.marking.normal s
      smoothNormal := by
        have h := (hhe_sm.contMDiff_tangentMap (by simp)).comp D.marking.smoothNormal
        have heq : (fun s : S => TotalSpace.mk' V ((he ∘ D.marking.map) s) (D.marking.normal s)) =
            tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀) ∘
              (fun s : S => TotalSpace.mk' V (D.marking.map s) (D.marking.normal s)) := by
          funext s
          exact TotalSpace.ext rfl (heq_of_eq (hmf (D.marking.map s) (D.marking.normal s)).symm)
        rw [heq]; exact h
      unit := fun s => by change D.metric.form (he.symm (he (D.marking.map s))) _ _ = -1; rw [he.symm_apply_apply]; exact D.marking.unit s
      orth := fun s v => by
        have hd_he : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀) (D.marking.map s) :=
          (hIso.1.contMDiffAt (by simp [eH])).mdifferentiableAt (by simp)
        have hd_m := D.marking.embedded.contMDiff.mdifferentiableAt (x := s) (by simp)
        change D.metric.form (he.symm (he (D.marking.map s))) (D.marking.normal s)
          (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) ((he : D.M → M₀) ∘ D.marking.map) s v) = 0
        rw [mfderiv_comp_apply s hd_he hd_m v, hmf, he.symm_apply_apply]
        exact D.marking.orth s v
      spacelike := fun s v hv => by
        have hd_he : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀) (D.marking.map s) :=
          (hIso.1.contMDiffAt (by simp [eH])).mdifferentiableAt (by simp)
        have hd_m := D.marking.embedded.contMDiff.mdifferentiableAt (x := s) (by simp)
        change 0 < D.metric.form (he.symm (he (D.marking.map s)))
          (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) ((he : D.M → M₀) ∘ D.marking.map) s v)
          (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) ((he : D.M → M₀) ∘ D.marking.map) s v)
        rw [mfderiv_comp_apply s hd_he hd_m v, hmf, he.symm_apply_apply]
        exact D.marking.spacelike s v hv }
  have hfn₀ : ∀ s : S, G₀.form (m₀.map s) (T₀.field (m₀.map s)) (m₀.normal s) < 0 := fun s => by
    change D.metric.form (he.symm (he (D.marking.map s))) (D.orient.field (he.symm (he (D.marking.map s)))) _ < 0; rw [he.symm_apply_apply]; exact D.future_normal s
  have hff₀ : ∀ (s : S) (u v : TangentSpace 𝓘(ℝ, X) s),
      G₀.sliceFlat 𝓘(ℝ, X) m₀.map s u v = a.metric.form s u v := fun s u v => by
    have hd_he : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀) (D.marking.map s) :=
      (hIso.1.contMDiffAt (by simp [eH])).mdifferentiableAt (by simp)
    have hd_m := D.marking.embedded.contMDiff.mdifferentiableAt (x := s) (by simp)
    change D.metric.form (he.symm (he (D.marking.map s)))
      (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) ((he : D.M → M₀) ∘ D.marking.map) s u)
      (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) ((he : D.M → M₀) ∘ D.marking.map) s v) = a.metric.form s u v
    rw [mfderiv_comp_apply s hd_he hd_m u, mfderiv_comp_apply s hd_he hd_m v, hmf, hmf, he.symm_apply_apply]
    exact D.first_form s u v
  have hsf₀ : m₀.HasSecondForm a.second := by
    intro D₀' hG₀' ht₀' s u W Y hW hY yEq
    obtain ⟨DM, hGM, htM⟩ := AtlasConnection.existsCompatibleTorsionFree D.metric.toPseudoRiemannianMetric
    have hY' : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
        (fun x : D.M => TotalSpace.mk' V (E := TangentSpace 𝓘(ℝ, V)) x (Y (he x))) (D.marking.map s) := by
      have hY_c : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
          ((fun y : M₀ => TotalSpace.mk' V y (Y y)) ∘ (he : D.M → M₀)) (D.marking.map s) :=
        ContMDiffAt.comp (g := fun y : M₀ => TotalSpace.mk' V y (Y y)) (f := (he : D.M → M₀))
          (D.marking.map s) hY (hhe_sm.contMDiffAt (x := D.marking.map s))
      have h := ContMDiffAt.comp (D.marking.map s)
        ((hhes_sm.contMDiff_tangentMap (by simp)).contMDiffAt
          (x := TotalSpace.mk' V (he (D.marking.map s)) (Y (he (D.marking.map s)))))
        hY_c
      have heq : (fun x : D.M => TotalSpace.mk' V x (Y (he x))) =
          tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) (he.symm : M₀ → D.M) ∘
            ((fun y : M₀ => TotalSpace.mk' V y (Y y)) ∘ (he : D.M → M₀)) := by
        funext x
        exact TotalSpace.ext (he.symm_apply_apply x).symm
          (heq_of_eq (hmfs (he x) (Y (he x))).symm)
      rw [heq]; exact h
    have hpre := localIsometry_preserves_connection hIso DM D₀' hGM htM hG₀' ht₀' (mem_univ (D.marking.map s))
      (fun x => Y (he x)) (hY'.mdifferentiableAt (by simp)) (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) D.marking.map s u)
    have hpush_eq : pushField eH (fun x => Y (he x)) = Y := by
      ext y
      have hev : (eH : D.M → M₀) = he := rfl
      have hsy : eH.symm y = he.symm y := by
        have h := eH.right_inv (by rw [openPartialHomeomorphOfOpenEmbedding_target]; exact ⟨he.symm y, he.apply_symm_apply y⟩)
        exact he.injective (h.trans (he.apply_symm_apply y).symm)
      unfold pushField
      rw [hev, hsy]
      exact (hmf (he.symm y) _).trans (by dsimp only; rw [he.apply_symm_apply])
    rw [hpush_eq] at hpre
    have hres := D.second_form DM hGM htM s u W (fun x => Y (he x)) hW hY'
      (yEq.mono fun z hz => by
        change Y (he (D.marking.map z)) = _
        have hd_he := hhe_sm.mdifferentiableAt (x := D.marking.map z) (by simp)
        have hd_m := D.marking.embedded.contMDiff.mdifferentiableAt (x := z) (by simp)
        have hch := mfderiv_comp_apply z hd_he hd_m (W z)
        exact hz.trans (hch.trans (hmf _ _)))
    have hG := congrArg (fun w => G₀.form (m₀.map s) (m₀.normal s) w) hpre
    have hG' : G₀.form (m₀.map s) (m₀.normal s)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀) (D.marking.map s)
          (DM.toFun (fun x => Y (he x)) (D.marking.map s) (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) D.marking.map s u))) =
        D.metric.form (D.marking.map s) (D.marking.normal s)
          (DM.toFun (fun x => Y (he x)) (D.marking.map s) (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) D.marking.map s u)) := by
      change D.metric.form (he.symm (he (D.marking.map s))) (D.marking.normal s) _ = _
      rw [hmf, he.symm_apply_apply]
    have hch_u : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀) (D.marking.map s) (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) D.marking.map s u) =
        mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) m₀.map s u :=
      (mfderiv_comp_apply s (hhe_sm.mdifferentiableAt (x := D.marking.map s) (by simp))
        (D.marking.embedded.contMDiff.mdifferentiableAt (x := s) (by simp)) u).symm
    change G₀.form (m₀.map s) (m₀.normal s) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀) (D.marking.map s) _) = G₀.form (m₀.map s) (m₀.normal s) (D₀'.toFun Y (m₀.map s) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (he : D.M → M₀) (D.marking.map s) (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, V) D.marking.map s u))) at hG
    rw [hch_u] at hG
    exact hG.symm.trans (hG'.trans hres)
  have himg_cauchy : eH '' range D.marking.map = range m₀.map := by
    ext y; simp [eH, m₀, range]
  have hcau₀ : T₀.IsCauchyOn (range m₀.map) univ := by
    have := D.cauchy.image_isometry hIso hOr
    rwa [himg_cauchy, openPartialHomeomorphOfOpenEmbedding_target, he.surjective.range_eq] at this
  have hcv_fwd (γ : ℝ → D.M) (t : ℝ) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ γ t) :
      curveVelocity (I := 𝓘(ℝ, V)) (he ∘ γ) t = curveVelocity (I := 𝓘(ℝ, V)) γ t :=
    (mfderiv_comp_apply t (hhe_sm.mdifferentiableAt (x := γ t) (by simp))
      (hγ.mdifferentiableAt (by simp)) (1 : ℝ)).trans (hmf _ _)
  have hcv_bwd (γ : ℝ → M₀) (t : ℝ) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ γ t) :
      curveVelocity (I := 𝓘(ℝ, V)) (he.symm ∘ γ) t = curveVelocity (I := 𝓘(ℝ, V)) γ t :=
    (mfderiv_comp_apply t (hhes_sm.mdifferentiableAt (x := γ t) (by simp))
      (hγ.mdifferentiableAt (by simp)) (1 : ℝ)).trans (hmfs _ _)
  have hft_bwd {p q : M₀} (c : SmoothCurvePiece 𝓘(ℝ, V) p q) (hc : c.IsFutureTimelike T₀) :
      (SmoothCurvePiece.mk c.start c.finish c.ordered (he.symm ∘ c.curve)
        (congrArg he.symm c.start_eq) (congrArg he.symm c.finish_eq)
        (fun t ht => hhes_sm.contMDiffAt.comp t (c.smooth t ht))).IsFutureTimelike D.orient := by
    refine ⟨fun t ht => hhes_sm.contMDiffAt.comp_contMDiffWithinAt t (hc.1 t ht), fun t ht => ?_⟩
    have hcv := hcv_bwd c.curve t (c.smooth t ht)
    have hpt := hc.2 t ht
    refine ⟨?_, ?_⟩
    · change D.metric.form (he.symm (c.curve t)) _ _ < 0; rw [hcv]; exact hpt.1
    · change D.metric.form (he.symm (c.curve t)) (D.orient.field (he.symm (c.curve t))) _ < 0; rw [hcv]; exact hpt.2
  have hft_fwd {x y : D.M} (c : SmoothCurvePiece 𝓘(ℝ, V) x y) (hc : c.IsFutureTimelike D.orient) :
      (SmoothCurvePiece.mk c.start c.finish c.ordered (he ∘ c.curve)
        (congrArg he c.start_eq) (congrArg he c.finish_eq)
        (fun t ht => hhe_sm.contMDiffAt.comp t (c.smooth t ht))).IsFutureTimelike T₀ := by
    refine ⟨fun t ht => hhe_sm.contMDiffAt.comp_contMDiffWithinAt t (hc.1 t ht), fun t ht => ?_⟩
    have hcv := hcv_fwd c.curve t (c.smooth t ht)
    have hpt := hc.2 t ht
    refine ⟨?_, ?_⟩
    · change D.metric.form (he.symm (he (c.curve t))) _ _ < 0; rw [hcv, he.symm_apply_apply]; exact hpt.1
    · change D.metric.form (he.symm (he (c.curve t))) (D.orient.field (he.symm (he (c.curve t)))) _ < 0
      rw [hcv, he.symm_apply_apply]; exact hpt.2
  have hfc_bwd {p q : M₀} (c : SmoothCurvePiece 𝓘(ℝ, V) p q) (hc : c.IsFutureCausal T₀) :
      (SmoothCurvePiece.mk c.start c.finish c.ordered (he.symm ∘ c.curve)
        (congrArg he.symm c.start_eq) (congrArg he.symm c.finish_eq)
        (fun t ht => hhes_sm.contMDiffAt.comp t (c.smooth t ht))).IsFutureCausal D.orient := by
    intro t ht
    have hcv := hcv_bwd c.curve t (c.smooth t ht)
    have hpt := hc t ht
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change D.metric.form (he.symm (c.curve t)) _ _ ≤ 0; rw [hcv]; exact hpt.1.1
    · change D.metric.form (he.symm (c.curve t)) (D.orient.field (he.symm (c.curve t))) _ ≤ 0; rw [hcv]; exact hpt.1.2
    · rw [hcv]; exact hpt.2
  have hfc_fwd {x y : D.M} (c : SmoothCurvePiece 𝓘(ℝ, V) x y) (hc : c.IsFutureCausal D.orient) :
      (SmoothCurvePiece.mk c.start c.finish c.ordered (he ∘ c.curve)
        (congrArg he c.start_eq) (congrArg he c.finish_eq)
        (fun t ht => hhe_sm.contMDiffAt.comp t (c.smooth t ht))).IsFutureCausal T₀ := by
    intro t ht
    have hcv := hcv_fwd c.curve t (c.smooth t ht)
    have hpt := hc t ht
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change D.metric.form (he.symm (he (c.curve t))) _ _ ≤ 0; rw [hcv, he.symm_apply_apply]; exact hpt.1.1
    · change D.metric.form (he.symm (he (c.curve t))) (D.orient.field (he.symm (he (c.curve t)))) _ ≤ 0
      rw [hcv, he.symm_apply_apply]; exact hpt.1.2
    · rw [hcv]; exact hpt.2
  have hchron_bwd : ∀ {p q : M₀}, T₀.Chronological p q → D.orient.Chronological (he.symm p) (he.symm q) := by
    intro p q h
    induction h with
    | single r => obtain ⟨c, hc⟩ := r; exact Relation.TransGen.single ⟨_, hft_bwd c hc⟩
    | tail _ r ih => obtain ⟨c, hc⟩ := r; exact Relation.TransGen.tail ih ⟨_, hft_bwd c hc⟩
  have hchron_fwd : ∀ {x y : D.M}, D.orient.Chronological x y → T₀.Chronological (he x) (he y) := by
    intro x y h
    induction h with
    | single r => obtain ⟨c, hc⟩ := r; exact Relation.TransGen.single ⟨_, hft_fwd c hc⟩
    | tail _ r ih => obtain ⟨c, hc⟩ := r; exact Relation.TransGen.tail ih ⟨_, hft_fwd c hc⟩
  have hchron_iff (x y : D.M) : T₀.Chronological (he x) (he y) ↔ D.orient.Chronological x y :=
    ⟨fun h => by simpa [he.symm_apply_apply] using hchron_bwd h, hchron_fwd⟩
  have hcaus_bwd : ∀ {p q : M₀}, T₀.Causal p q → D.orient.Causal (he.symm p) (he.symm q) := by
    intro p q h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ r ih => obtain ⟨c, hc⟩ := r; exact Relation.ReflTransGen.tail ih ⟨_, hfc_bwd c hc⟩
  have hcaus_fwd : ∀ {x y : D.M}, D.orient.Causal x y → T₀.Causal (he x) (he y) := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ r ih => obtain ⟨c, hc⟩ := r; exact Relation.ReflTransGen.tail ih ⟨_, hfc_fwd c hc⟩
  have hcaus_iff (x y : D.M) : T₀.Causal (he x) (he y) ↔ D.orient.Causal x y :=
    ⟨fun h => by simpa [he.symm_apply_apply] using hcaus_bwd h, hcaus_fwd⟩
  have hex_chain : ∀ {p q : M₀} (P : T₀.CausalChainWithin univ p q),
      ∃ Q : D.orient.CausalChainWithin univ (he.symm p) (he.symm q), P.image ⊆ he '' Q.image := by
    intro p q P
    induction P with
    | nil _ =>
      exact ⟨.nil _ (mem_univ _), fun z hz => by
        simp only [TimeOrientation.CausalChainWithin.image, mem_singleton_iff] at hz; subst hz
        exact ⟨he.symm _, by simp only [TimeOrientation.CausalChainWithin.image, mem_singleton_iff], he.apply_symm_apply _⟩⟩
    | snoc prev c hc _ ih =>
      obtain ⟨Q, hQ⟩ := ih
      let c' : SmoothCurvePiece 𝓘(ℝ, V) (he.symm _) (he.symm _) :=
        { start := c.start, finish := c.finish, ordered := c.ordered
          curve := he.symm ∘ c.curve
          start_eq := congrArg he.symm c.start_eq
          finish_eq := congrArg he.symm c.finish_eq
          smooth := fun t ht => hhes_sm.contMDiffAt.comp t (c.smooth t ht) }
      refine ⟨TimeOrientation.CausalChainWithin.snoc Q c' (hfc_bwd c hc) (mapsTo_univ _ _),
        fun z hz => ?_⟩
      simp only [TimeOrientation.CausalChainWithin.image, mem_union] at hz
      rcases hz with hz | ⟨t, ht, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := hQ hz
        exact ⟨x, by simp only [TimeOrientation.CausalChainWithin.image, mem_union]; exact Or.inl hx, rfl⟩
      · exact ⟨he.symm (c.curve t),
          by simp only [TimeOrientation.CausalChainWithin.image, mem_union]; exact Or.inr ⟨t, ht, rfl⟩,
          he.apply_symm_apply _⟩
  have hach₀ : CauchySplitting.Achronal T₀ (range m₀.map) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
    exact D.achronal _ (mem_range_self s) _ (mem_range_self t) ((hchron_iff _ _).1 h)
  have hsc₀ : T₀.StronglyCausal := by
    intro p U oU hpU
    obtain ⟨W, oW, hpW, hWU, hcap⟩ :=
      D.stronglyCausal (he.symm p) (he.symm '' U) (he.symm.isOpenMap U oU) ⟨p, hpU, rfl⟩
    refine ⟨he '' W, he.isOpenMap W oW, ⟨he.symm p, hpW, he.apply_symm_apply p⟩,
      by rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, hyeq⟩ := hWU hx; rwa [← hyeq, he.apply_symm_apply],
      ?_⟩
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ P
    obtain ⟨Q, hQ⟩ := hex_chain P
    have hP := hcap (by rwa [he.symm_apply_apply]) (by rwa [he.symm_apply_apply]) Q
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hQ hz
    obtain ⟨u, hu, heq⟩ := hP hw
    rwa [← heq, he.apply_symm_apply]
  have hcd₀ : ∀ p q : M₀, IsCompact (T₀.causalDiamond p q) := by
    intro p q
    have heq : T₀.causalDiamond p q = he '' D.orient.causalDiamond (he.symm p) (he.symm q) := by
      ext z; constructor
      · rintro ⟨h1, h2⟩
        refine ⟨he.symm z, ⟨(hcaus_iff _ _).1 (by simpa [he.apply_symm_apply] using h1),
          (hcaus_iff _ _).1 (by simpa [he.apply_symm_apply] using h2)⟩, he.apply_symm_apply z⟩
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
        exact ⟨by simpa [he.apply_symm_apply] using (hcaus_iff _ _).2 h1,
          by simpa [he.apply_symm_apply] using (hcaus_iff _ _).2 h2⟩
    rw [heq]
    exact (D.compactDiamonds (he.symm p) (he.symm q)).image he.continuous
  refine ⟨⟨M₀, G₀, hvac₀, T₀, m₀, hfn₀, hff₀, hsf₀, hach₀, hcau₀, hsc₀, hcd₀⟩,
    he, ⟨he.isOpenEmbedding, hIso, hOr, fun _ => rfl, fun s => hmf _ _⟩, he.surjective⟩

end

end TruthMines.Core.Geometry.Lorentzian.MGHD
