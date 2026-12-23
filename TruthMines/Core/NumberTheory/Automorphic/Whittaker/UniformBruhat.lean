module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UniformSupport

/-!
# A simultaneous compact Bruhat projection
-/

@[expose] public section

open Matrix Set Topology Representation

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.UniformJacquet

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

/-- All parameter members can be projected through the same compact level at
each step of the Bruhat filtration. We retain equality against the
space of linear evaluations invariant under the chosen level. -/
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

end UniformJacquet
