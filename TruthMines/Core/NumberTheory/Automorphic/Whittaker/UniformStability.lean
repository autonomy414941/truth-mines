module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.PrincipalSeries
public import TruthMines.Core.NumberTheory.Automorphic.LocalTopology
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.StableJacquet

/-! # Uniform stabilization of Jacquet integrals

A common right level controls compact flag support. Uniform Bruhat averaging then gives one stabilized integral for the entire parameter family.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.UniformJacquet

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
  have hAvg (i : I) := exists_compact_average_preserving_linear
    (twistedSeries v (a i) ψ) (twistedSeries_smooth v (a i) ψ hψ.1) J hJ (f i)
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
