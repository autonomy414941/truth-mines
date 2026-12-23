module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.PrincipalSeries

/-!
# Compact flag support for uniformly smooth parameter families
-/

@[expose] public section

open Matrix Set Topology Filter Representation

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.UniformJacquet

open LinearAlgebra.GeneralLinear Arith Whittaker.Support Whittaker.FlagGeometry

section CompactConjugation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A compact family of translates of a fixed level has a common open
right level, without requiring a finite parameter set. -/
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
  have hOne (y : G) (_ : y ∈ C) :
      ∀ᶠ p : G × G in 𝓝 ((1 : G),y), p.2⁻¹*p.1*p.2 ∈ H := by
    have hcont : Continuous (fun p : G × G => p.2⁻¹*p.1*p.2) :=
      (continuous_snd.inv.mul continuous_fst).mul continuous_snd
    have hy : y⁻¹*1*y ∈ H := by simp
    exact hcont.continuousAt.eventually (H.isOpen.mem_nhds hy)
  have hall : ∀ᶠ x : G in 𝓝 1, ∀ y ∈ C, y⁻¹*x*y ∈ H :=
    hC.eventually_forall_of_forall_eventually
      (P := fun x y : G => y⁻¹*x*y ∈ H) hOne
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

end UniformJacquet
