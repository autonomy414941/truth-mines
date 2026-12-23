module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.PrincipalSeries
public import TruthMines.Core.NumberTheory.Automorphic.LocalTopology

/-! Stable and uniform Jacquet integration. Compact cutoffs stabilize to the
open-cell Haar-normalized Whittaker functional; this is not whole-group absolute integrability. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

section

open Matrix Set Topology Filter MeasureTheory Representation


namespace StableJacquet

open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.Exhaustion Whittaker.Genericity
open Whittaker.HaarIntegral Whittaker.Support Whittaker.SupportFiltration Whittaker.FlagOrbits

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
variable (α : Fin n → ℂˣ)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Vπ" => UnramifiedPrincipalSeriesSpace v α
local notation "L" => (Fin.revPerm (n := n))
local notation "U" => inversionUnipotent Fv L
local notation "w₀" => Gn.perm Fv L
local notation "μ" => inversionUnipotentHaar v L

theorem integrand_integrableOn (ψ : U →* ℂˣ) (hψ : IsOpen (ψ.ker : Set U))
    (f : Vπ) (m : ℕ) :
    IntegrableOn (jacquetIntegrand v α ψ f) ((unipotentLevel v m : OpenSubgroup U) : Set U) μ := by
  exact (jacquetIntegrand_continuous v α ψ hψ f).continuousOn.integrableOn_compact
    (unipotentLevel_isCompact v m)

def partialIntegral (ψ : U →* ℂˣ) (hψ : IsOpen (ψ.ker : Set U)) (m : ℕ) : Vπ →ₗ[ℂ] ℂ where
  toFun f := ∫ u in ((unipotentLevel v m : OpenSubgroup U) : Set U), jacquetIntegrand v α ψ f u ∂μ
  map_add' f g := by
    change (∫ u in ((unipotentLevel v m : OpenSubgroup U) : Set U),
      jacquetIntegrand v α ψ (f + g) u ∂μ) = _
    rw [jacquetIntegrand_add]
    exact integral_add (integrand_integrableOn v α ψ hψ f m) (integrand_integrableOn v α ψ hψ g m)
  map_smul' c f := by
    change (∫ u in ((unipotentLevel v m : OpenSubgroup U) : Set U),
      jacquetIntegrand v α ψ (c • f) u ∂μ) = _
    rw [jacquetIntegrand_smul]
    exact integral_smul c _

theorem partialIntegral_invariant (ψ : U →* ℂˣ) (hψ : IsOpen (ψ.ker : Set U)) (m : ℕ)
    (a : U) (ha : a ∈ unipotentLevel v m) (f : Vπ) :
    partialIntegral v α ψ hψ m (twistedSeries v α ψ a f) = partialIntegral v α ψ hψ m f := by
  let J := unipotentLevel (n := n) v m
  let S : Set U := (J : Set U)
  have hmeas : MeasurableSet S := J.isOpen.measurableSet
  have hm (u : U) : a⁻¹*u ∈ S ↔ u ∈ S := by
    change a⁻¹*u ∈ J ↔ u ∈ J
    exact J.toSubgroup.mul_mem_cancel_left (J.inv_mem ha)
  change (∫ u in S, jacquetIntegrand v α ψ (twistedSeries v α ψ a f) u ∂μ) =
    ∫ u in S, jacquetIntegrand v α ψ f u ∂μ
  rw [← integral_indicator hmeas,← integral_indicator hmeas]
  calc
    _ = ∫ u, S.indicator (jacquetIntegrand v α ψ f) (a⁻¹*u) ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      change S.indicator (jacquetIntegrand v α ψ (twistedSeries v α ψ a f)) u =
        S.indicator (jacquetIntegrand v α ψ f) (a⁻¹*u)
      by_cases hu : u ∈ S
      · rw [Set.indicator_of_mem hu,Set.indicator_of_mem ((hm u).mpr hu),jacquetIntegrand_translate]
      · simp [hu,not_congr (hm u)]
    _ = _ := integral_mul_left_eq_self _ _

private theorem eventual_kills_coinvariantKer (ψ : U →* ℂˣ) (hψ : IsOpen (ψ.ker : Set U))
    (z : Vπ) (hz : z ∈ Coinvariants.ker (twistedSeries v α ψ)) :
    ∀ᶠ m in atTop, partialIntegral v α ψ hψ m z = 0 := by
  classical
  let ρ := twistedSeries v α ψ
  obtain ⟨S,hS,hzS⟩ := Submodule.mem_span_finite_of_mem_span hz
  have hgen (s : S) : ∃ a : U, ∃ f : Vπ, s.val = ρ a f - f := by
    obtain ⟨⟨a,f⟩,he⟩ := hS s.property
    exact ⟨a,f,he.symm⟩
  choose a f hdef using hgen
  have heach : ∀ᶠ m in atTop, ∀ s : S, a s ∈ unipotentLevel v m := by
    have hall := (Filter.eventually_all_finite (Set.finite_univ : (Set.univ : Set S).Finite)).2
      (fun s _ => eventually_mem_unipotentLevel v (a s))
    filter_upwards [hall] with m hm s
    exact hm s (Set.mem_univ _)
  filter_upwards [heach] with m hm
  let I := partialIntegral v α ψ hψ m
  have hspan : Submodule.span ℂ (S : Set Vπ) ≤ LinearMap.ker I := by
    apply Submodule.span_le.mpr
    intro s hs
    have he : s = ρ (a ⟨s,hs⟩) (f ⟨s,hs⟩)-f ⟨s,hs⟩ := hdef ⟨s,hs⟩
    have hinv := partialIntegral_invariant v α ψ hψ m (a ⟨s,hs⟩) (hm ⟨s,hs⟩) (f ⟨s,hs⟩)
    change I s = 0
    calc
      I s = I (ρ (a ⟨s,hs⟩) (f ⟨s,hs⟩)-f ⟨s,hs⟩) := congrArg I he
      _ = 0 := (map_sub I _ _).trans (sub_eq_zero.mpr hinv)
  exact hspan hzS

private theorem partialIntegral_eventually_openCell (ψ : U →* ℂˣ)
    (hψ : IsOpen (ψ.ker : Set U)) (z : openCellSpace v α) :
    ∀ᶠ m in atTop, partialIntegral v α ψ hψ m z.val = jacquetIntegral v α ψ hψ z := by
  obtain ⟨m₀,hm₀⟩ := exists_unipotentLevel_of_compact v (openCell_support_eq_compact_preimage v α z)
  filter_upwards [eventually_ge_atTop m₀] with m hm
  change (∫ u in ((unipotentLevel v m : OpenSubgroup U) : Set U), jacquetIntegrand v α ψ z.val u ∂μ) =
     ∫ u, jacquetIntegrand v α ψ z u ∂μ
  apply setIntegral_jacquetIntegrand_eq (S := flagSupport v α z.val)
    v α ψ z.val (Subset.refl _)
  intro u hu
  exact unipotentLevel_monotone v hm
    (hm₀ ((leftFlag_mem_flagSupport v α z.val (w₀ * u.val⁻¹)).mp hu))

attribute [local irreducible] partialIntegral in
private theorem partialIntegral_eventually_of_openCellRep (ψ : U →* ℂˣ)
    (hopen : IsOpen (ψ.ker : Set U)) (f : Vπ) (z : openCellSpace v α)
    (hk : f-z.val ∈ Coinvariants.ker (twistedSeries v α ψ)) :
    ∀ᶠ m in atTop, partialIntegral v α ψ hopen m f = jacquetIntegral v α ψ hopen z := by
  filter_upwards [eventual_kills_coinvariantKer v α ψ hopen (f-z.val) hk,
    partialIntegral_eventually_openCell v α ψ hopen z] with m hm hm'
  have hp : partialIntegral v α ψ hopen m f = partialIntegral v α ψ hopen m z.val :=
    sub_eq_zero.mp ((map_sub (partialIntegral v α ψ hopen m) f z.val).symm.trans hm)
  exact hp.trans hm'

private theorem open_representative_surj (ψ : U →* ℂˣ) (hψ : SmoothGeneric ψ) :
    Function.Surjective (fun z : openCellSpace v α => principalCoinvariantMk v α ψ z.val) := by
  intro q
  obtain ⟨c,hc⟩ := openInclusion_coinvariants_surjective v α ψ hψ q
  obtain ⟨z,hz⟩ := Coinvariants.mk_surjective (openCellSeries v α ψ) c
  refine ⟨z,?_⟩
  have hl := (openCoinvariantMap_mk v α ψ z).symm
  have hr := (congrArg (openCoinvariantMap v α ψ) hz).trans hc
  exact hl.trans hr

private theorem openCell_integral_mk_eq (ψ : U →* ℂˣ)
    (hopen : IsOpen (ψ.ker : Set U)) (hψ : SmoothGeneric ψ) (f : openCellSpace v α) :
    jacquetIntegral v α ψ hopen f =
      whittakerCoinvariantsEquiv v α ψ hψ (principalCoinvariantMk v α ψ f.val) :=
  (whittakerFunctional_openCell v α ψ hψ f).symm

private theorem principal_sub_in_ker (ψ : U →* ℂˣ) (f g : Vπ)
    (h : principalCoinvariantMk v α ψ f = principalCoinvariantMk v α ψ g) :
    f-g ∈ Coinvariants.ker (G := U) (V := Vπ) (twistedSeries v α ψ) :=
  (Submodule.Quotient.eq (Coinvariants.ker (G := U) (V := Vπ) (twistedSeries v α ψ))).mp h

theorem whittakerFunctional_eventually_partialIntegral (ψ : U →* ℂˣ)
    (hopen : IsOpen (ψ.ker : Set U)) (hψ : SmoothGeneric ψ) (f : Vπ) :
    ∀ᶠ m in atTop, partialIntegral v α ψ hopen m f = whittakerFunctional v α ψ hψ f := by
  obtain ⟨z,hz⟩ := open_representative_surj v α ψ hψ (principalCoinvariantMk v α ψ f)
  have hc : f-z.val ∈ Coinvariants.ker (G := U) (V := Vπ) (twistedSeries v α ψ) :=
    principal_sub_in_ker v α ψ f z.val hz.symm
  have hstable := partialIntegral_eventually_of_openCellRep v α ψ hopen f z hc
  have hLambda := openCell_integral_mk_eq v α ψ hopen hψ z
  have hq := congrArg (fun x : Coinvariants (G := U) (V := Vπ) (twistedSeries v α ψ) =>
    whittakerCoinvariantsEquiv v α ψ hψ x) hz
  have he : jacquetIntegral v α ψ hopen z = whittakerFunctional v α ψ hψ f :=
    hLambda.trans hq
  exact hstable.mono fun _ hm => hm.trans he

end StableJacquet

end

section

namespace UniformJacquet

section UniformSupportPart

open Matrix Set Topology Filter Representation

open LinearAlgebra.GeneralLinear Arith Whittaker.Support Whittaker.FlagGeometry

section CompactConjugation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Compact conjugations preserve a common open level. -/
theorem exists_openSubgroup_conjugate_inside (H : OpenSubgroup G) (C : Set G) (hC : IsCompact C) :
    ∃ J : OpenSubgroup G, ∀ x ∈ J, ∀ y ∈ C, y⁻¹*x*y ∈ H := by
  let S : Subgroup G := ⨅ y : C, H.toSubgroup.comap (MulAut.conj y.val⁻¹).toMonoidHom
  have hS (x : G) : x ∈ S ↔ ∀ y ∈ C, y⁻¹*x*y ∈ H := by
    rw [Subgroup.mem_iInf]
    constructor
    · intro hx y hy
      have hyx := hx ⟨y,hy⟩
      change y⁻¹*x*(y⁻¹)⁻¹ ∈ H at hyx
      simpa only [inv_inv] using hyx
    · intro hx y
      change y.val⁻¹*x*(y.val⁻¹)⁻¹ ∈ H
      rw [inv_inv]
      exact hx y.val y.property
  have hall := eventually_conjugate_mem_of_isCompact H hC
  have hopen : IsOpen (S : Set G) := S.isOpen_of_mem_nhds
    (hall.mono fun x hx => (hS x).mpr hx)
  exact ⟨⟨S,hopen⟩,fun x hx => (hS x).mp hx⟩

end CompactConjugation

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "X" => Flag n Fv

variable {I : Type*} (a : I → (Fin n → ℂˣ)) (f : ∀ i, UnramifiedPrincipalSeriesSpace v (a i))

def compactFamilySupport : Set Kv :=
  {k | ∃ i, value v (a i) k.val (f i) ≠ 0}

theorem compactFamilySupport_isClosed (H : OpenSubgroup Kv)
    (hH : ∀ i (k : Kv) (h : H), value v (a i) (k*h.val).val (f i) =
      value v (a i) k.val (f i)) :
    IsClosed (compactFamilySupport v a f) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro k hk
  let e := Homeomorph.mulLeft k
  have hn : e '' (H : Set Kv) ∈ 𝓝 k := by
    have ho : IsOpen (e '' (H : Set Kv)) := e.isOpenMap _ H.isOpen
    apply ho.mem_nhds
    exact ⟨1,H.one_mem,by simp [e]⟩
  refine Filter.mem_of_superset hn ?_
  rintro _ ⟨u,hu,rfl⟩ hsup
  obtain ⟨i,hi⟩ := hsup
  let u' : H := ⟨u,hu⟩
  have hi' : value v (a i) (k*u'.val).val (f i) ≠ 0 := hi
  rw [hH i k u'] at hi'
  exact hk ⟨i,hi'⟩

theorem flagSupport_union_eq_compact_image :
    ⋃ i, flagSupport v (a i) (f i) =
      (fun k : Kv => leftFlag k.val) '' compactFamilySupport v a f := by
  ext x
  constructor
  · intro hx
    rcases mem_iUnion.mp hx with ⟨j,g,hg,rfl⟩
    obtain ⟨b,hb,k,hk,hg'⟩ := finitePlace_iwasawa n v g
    let b' : upperBorel (F := Fv) n := ⟨b,hb⟩
    let k' : Kv := ⟨k,hk⟩
    have hflags : leftFlag g = leftFlag k'.val := by
      rw [hg']
      exact leftFlag_borel_mul b' k
    have hk' := (value_ne_zero_iff_leftFlag_eq v (a j) (f j) hflags).mp hg
    exact ⟨k',⟨j,hk'⟩,hflags.symm⟩
  · rintro ⟨k,⟨j,hj⟩,rfl⟩
    exact mem_iUnion.mpr ⟨j,(leftFlag_mem_flagSupport v (a j) (f j) _).mpr hj⟩

theorem flagSupport_union_isCompact_of_common_level (H : OpenSubgroup Kv)
    (hH : ∀ i (k : Kv) (h : H), value v (a i) (k*h.val).val (f i) =
      value v (a i) k.val (f i)) :
    IsCompact (⋃ i, flagSupport v (a i) (f i)) := by
  let _ : CompactSpace Kv := isCompact_iff_compactSpace.mp (finitePlaceIntegralSubgroup_isCompact n v)
  rw [flagSupport_union_eq_compact_image v a f]
  exact (compactFamilySupport_isClosed v a f H hH).isCompact.image
    (leftFlag_isOpenQuotientMap.continuous.comp continuous_subtype_val)

end UniformSupportPart

section UniformBruhatPart

open Matrix Set Topology Representation

open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.Exhaustion Whittaker.DoubleCells
open Whittaker.FlagGeometry Whittaker.FlagOrbits Whittaker.Genericity Whittaker.Support
open Whittaker.SupportFiltration Whittaker.SmoothAveraging

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Nv" => inversionUnipotent Fv (Fin.revPerm (n := n))
local notation "X" => Flag n Fv

variable {I : Type*} (a : I → (Fin n → ℂˣ))

def UniformRightFixed (f : ∀ i, UnramifiedPrincipalSeriesSpace v (a i)) : Prop :=
  ∃ H : OpenSubgroup Gv, ∀ i x, x ∈ H → unramifiedPrincipalSeries v (a i) x (f i) = f i

theorem uniform_family_support_compact
    (f : ∀ i, UnramifiedPrincipalSeriesSpace v (a i))
    (hf : UniformRightFixed v a f) : IsCompact (⋃ i, flagSupport v (a i) (f i)) := by
  obtain ⟨H,hH⟩ := hf
  let incl : Kv →* Gv := (finitePlaceIntegralSubgroup n v).subtype
  let H' : OpenSubgroup Kv := ⟨H.toSubgroup.comap incl,H.isOpen.preimage continuous_subtype_val⟩
  apply flagSupport_union_isCompact_of_common_level v a f H'
  intro i k u
  have hu : u.val.val ∈ H := u.property
  have he := congrArg (value v (a i) k.val) (hH i u.val.val hu)
  exact he

private theorem fixed_span_of_conjugate_level
    (α : Fin n → ℂˣ) (ψ : Nv →* ℂˣ) (J : Subgroup Nv) (H : OpenSubgroup Gv)
    (f z : UnramifiedPrincipalSeriesSpace v α)
    (hf : ∀ x∈H, unramifiedPrincipalSeries v α x f = f)
    (hz : z ∈ Submodule.span ℂ (Set.range fun u : J => twistedSeries v α ψ u.val f))
    (x : Gv) (hx : ∀ u : J, u.val.val⁻¹*x*u.val.val ∈ H) :
    unramifiedPrincipalSeries v α x z = z := by
  let π := unramifiedPrincipalSeries v α
  refine Submodule.span_induction (p := fun w _ => π x w = w) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨u,rfl⟩
    have hF : π (u.val.val⁻¹*x*u.val.val) f = f := hf _ (hx u)
    change π x (twistedSeries v α ψ u.val f) = twistedSeries v α ψ u.val f
    rw [twistedSeries_apply,LinearMap.map_smul]
    congr 1
    have he : x*u.val.val = u.val.val*(u.val.val⁻¹*x*u.val.val) := by group
    calc
      π x (π u.val.val f) = π (x*u.val.val) f := by rw [map_mul]; rfl
      _ = π u.val.val (π (u.val.val⁻¹*x*u.val.val) f) := by rw [he,map_mul]; rfl
      _ = _ := congrArg (π u.val.val) hF
  · exact map_zero _
  · intro y z _ _ hy hz
    rw [map_add,hy,hz]
  · intro c y _ hy
    rw [LinearMap.map_smul,hy]

/-- Evaluate an invariant functional through its coinvariant factorization. -/
private theorem eval_eq_of_coinvariants_eq {T E : Type*}
    [Monoid T] [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ T E)
    (A : E →ₗ[ℂ] ℂ) (hA : ∀ g : T, A.comp (ρ g) = A) {x y : E}
    (h : Coinvariants.mk ρ x = Coinvariants.mk ρ y) : A x = A y :=
  congrArg (Coinvariants.lift ρ A hA) h

set_option maxHeartbeats 400000 in
/-- Uniform Bruhat averaging preserves the evaluations fixed by its level. -/
theorem uniform_higher_support (ψ : Nv →* ℂˣ) (hψ : SmoothGeneric ψ)
    (r : ℕ) (hr : r < reverseScore n)
    (f : ∀ i, UnramifiedPrincipalSeriesSpace v (a i))
    (hf : UniformRightFixed v a f)
    (hs : ∀ i, flagSupport v (a i) (f i) ⊆ scoreAtLeast v r) :
    ∃ M : ℕ, ∃ z : ∀ i, UnramifiedPrincipalSeriesSpace v (a i),
      UniformRightFixed v a z ∧
      (∀ i, flagSupport v (a i) (z i) ⊆ scoreAtLeast v (r+1)) ∧
      ∀ i (A : UnramifiedPrincipalSeriesSpace v (a i) →ₗ[ℂ] ℂ),
        (∀ (g : (unipotentLevel v M).toSubgroup) (x : UnramifiedPrincipalSeriesSpace v (a i)),
          A (twistedSeries v (a i) ψ g.val x) = A x) → A (z i) = A (f i) := by
  classical
  let S := ⋃ i, flagSupport v (a i) (f i)
  have hSc : IsCompact S := uniform_family_support_compact v a f hf
  have hsub : S ⊆ scoreAtLeast v r := by
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq
    exact hs i hi
  obtain ⟨M,hCover⟩ := exists_level_covering_compact_support v ψ hψ r hr hSc hsub
  let J : Subgroup Nv := (unipotentLevel v M).toSubgroup
  have hJ : IsCompact (J : Set Nv) := unipotentLevel_isCompact v M
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have htop : IsCompact ((⊤ : Subgroup J) : Set J) := by
    simpa only [Subgroup.coe_top] using (isCompact_univ : IsCompact (Set.univ : Set J))
  -- The adopted compact average is applied to the restricted, not ambient,
  -- representation. Its coinvariant relation preserves every J-fixed test.
  have hAvg (i : I) :
      ∃ z : UnramifiedPrincipalSeriesSpace v (a i),
        z ∈ Submodule.span ℂ (Set.range fun u : J =>
          twistedSeries v (a i) ψ u.val (f i)) ∧
        (∀ A : UnramifiedPrincipalSeriesSpace v (a i) →ₗ[ℂ] ℂ,
          (∀ (g : J) (w : UnramifiedPrincipalSeriesSpace v (a i)),
            A (twistedSeries v (a i) ψ g.val w) = A w) → A z = A (f i)) ∧
        ∀ g : J, twistedSeries v (a i) ψ g.val z = z := by
    let τ := (twistedSeries v (a i) ψ).comp J.subtype
    have hτ : IsSmooth (G := ↥J) (V := UnramifiedPrincipalSeriesSpace v (a i)) τ := by
      intro w
      change IsOpen ((Subtype.val : J → Nv) ⁻¹'
        {g | twistedSeries v (a i) ψ g w = w})
      exact (twistedSeries_smooth v (a i) ψ hψ.1 w).preimage continuous_subtype_val
    obtain ⟨z,hspan,hq,hfix⟩ := exists_compact_average
      (G := ↥J) (V := UnramifiedPrincipalSeriesSpace v (a i)) τ hτ ⊤ htop (f i)
    refine ⟨z,?_,?_,fun g => hfix ⟨g,trivial⟩⟩
    · refine Submodule.span_mono ?_ hspan
      rintro _ ⟨g,rfl⟩
      exact ⟨g.val,rfl⟩
    · intro A hA
      have hτA (g : J) : A.comp (τ g) = A := LinearMap.ext (hA g)
      exact eval_eq_of_coinvariants_eq
        (T := ↥J) (E := UnramifiedPrincipalSeriesSpace v (a i)) τ A hτA hq
  choose z hspan hq hfix using hAvg
  refine ⟨M,z,?_,?_,hq⟩
  · obtain ⟨H,hH⟩ := hf
    let C : Set Gv := Subtype.val '' (J : Set Nv)
    have hC : IsCompact C := hJ.image continuous_subtype_val
    obtain ⟨H',hH'⟩ := exists_openSubgroup_conjugate_inside H C hC
    refine ⟨H',fun i x hx => ?_⟩
    exact fixed_span_of_conjugate_level v (a i) ψ J H (f i) (z i) (hH i) (hspan i) x
      (fun u => hH' x hx u.val.val ⟨u.val,u.property,rfl⟩)
  · intro i
    exact higher_support_of_fixed_span v (a i) ψ r M hsub hCover (f i) (z i)
      (fun q hq => mem_iUnion.mpr ⟨i,hq⟩) (hspan i) (hfix i)

end UniformBruhatPart

section UniformStabilityPart

open Filter Matrix Set Topology Representation MeasureTheory

open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.DoubleCells Whittaker.Exhaustion
open Whittaker.FlagGeometry Whittaker.FlagOrbits Whittaker.FreeOpenOrbit Whittaker.Genericity
open Whittaker.Support Whittaker.SupportFiltration Whittaker.StableJacquet Whittaker.HaarIntegral

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "Xv" => Flag n Fv
local notation "Cv" => flagCell (F := Fv) L
local notation "μ" => inversionUnipotentHaar v L
local notation "w₀" => Gn.perm Fv L

variable {I : Type*} (a : I → (Fin n → ℂˣ))

/-- A common open right level gives a uniform Jacquet cutoff. -/
theorem uniform_stabilization (ψ : Nv →* ℂˣ) (hψ : SmoothGeneric ψ)
    (f : ∀ i, UnramifiedPrincipalSeriesSpace v (a i)) (hf : UniformRightFixed v a f) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ i,
      partialIntegral v (a i) ψ hψ.1 m (f i) = whittakerFunctional v (a i) ψ hψ (f i) := by
  have hRank (r : ℕ) (hr : r ≤ reverseScore n) : ∃ m₀ : ℕ,
      ∃ z : ∀ i, UnramifiedPrincipalSeriesSpace v (a i),
      UniformRightFixed v a z ∧
      (∀ i, flagSupport v (a i) (z i) ⊆ scoreAtLeast v r) ∧
      ∀ m ≥ m₀, ∀ i,
        partialIntegral v (a i) ψ hψ.1 m (z i) = partialIntegral v (a i) ψ hψ.1 m (f i) := by
    induction r with
    | zero => exact ⟨0,f,hf,fun _ _ _ => Nat.zero_le _,fun _ _ _ => rfl⟩
    | succ r ih =>
      obtain ⟨m₀,z,hz,hzs,hzq⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨m₁,y,hy,hys,hyq⟩ := uniform_higher_support v a ψ hψ r hr z hz hzs
      refine ⟨max m₀ m₁,y,hy,hys,fun m hm i => ?_⟩
      have h₁ : m₁ ≤ m := (le_max_right _ _).trans hm
      have h₀ : m₀ ≤ m := (le_max_left _ _).trans hm
      have hp : partialIntegral v (a i) ψ hψ.1 m (y i) =
          partialIntegral v (a i) ψ hψ.1 m (z i) :=
        hyq i (partialIntegral v (a i) ψ hψ.1 m) (fun g x =>
          partialIntegral_invariant v (a i) ψ hψ.1 m g.val
            (unipotentLevel_monotone v h₁ g.property) x)
      exact hp.trans (hzq m h₀ i)
  obtain ⟨m₀,z,hz,hzs,hzq⟩ := hRank (reverseScore n) le_rfl
  let S : Set Xv := ⋃ i, flagSupport v (a i) (z i)
  have hSc : IsCompact S := uniform_family_support_compact v a z hz
  have hSC : S ⊆ Cv := by
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq
    exact (flagScore_eq_reverseScore_iff q).mp
      (le_antisymm (flagScore_le_reverseScore q) (hzs i hi))
  obtain ⟨m₁,hm₁⟩ := exists_unipotentLevel_of_compact v
    (longestOrbit_compact_preimage v hSc hSC)
  have hg (m : ℕ) (hm : m₁ ≤ m) (i : I) :
      partialIntegral v (a i) ψ hψ.1 m (z i) = ∫ u, jacquetIntegrand v (a i) ψ (z i) u ∂μ := by
    change (∫ u in ((unipotentLevel v m : OpenSubgroup Nv) : Set Nv),
      jacquetIntegrand v (a i) ψ (z i) u ∂μ) = _
    apply setIntegral_jacquetIntegrand_eq (S := S) v (a i) ψ (z i)
      (fun u hu => mem_iUnion.mpr ⟨i, hu⟩)
    intro u hu
    exact unipotentLevel_monotone v hm (hm₁ hu)
  refine ⟨max m₀ m₁,fun m hm i => ?_⟩
  let C : ℂ := ∫ u, jacquetIntegrand v (a i) ψ (z i) u ∂μ
  have hC (p : ℕ) (hp : max m₀ m₁ ≤ p) : partialIntegral v (a i) ψ hψ.1 p (f i) = C :=
    (hzq p ((le_max_left _ _).trans hp) i).symm.trans (hg p ((le_max_right _ _).trans hp) i)
  obtain ⟨p,hp,hp'⟩ := ((eventually_ge_atTop (max m₀ m₁)).and
    (whittakerFunctional_eventually_partialIntegral v (a i) ψ hψ.1 hψ (f i))).exists
  exact (hC m hm).trans ((hC p hp).symm.trans hp')

end UniformStabilityPart

end UniformJacquet

end

end Whittaker
