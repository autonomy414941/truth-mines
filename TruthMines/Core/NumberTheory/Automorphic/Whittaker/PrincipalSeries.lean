module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.HaarIntegral
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.SupportFiltration

/-!
# Rodier uniqueness for the smooth normalized unramified principal series

The theorem is the minimal-parabolic case of Rodier uniqueness used in Casselman–Shalika, *The unramified principal series of p-adic groups II*, Compositio Mathematica 41 (1980), §§1.1–1.7. The quotient is that of the actual locally constant normalized induced representation. The Haar formula is made only on open-cell supported vectors. No irreducibility of the inducing tuple is assumed.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

section

open Matrix Set Topology Representation MeasureTheory
open scoped ENNReal
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open Exhaustion FlagGeometry DoubleCells
open Genericity FlagOrbits FreeOpenOrbit
open Support SmoothAveraging CompactAveraging
open SupportFiltration HaarIntegral Witness



variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
variable (α : Fin n → ℂˣ)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "L" => Fin.revPerm (n := n)
local notation "Nv" => inversionUnipotent Fv L
local notation "Xv" => Flag n Fv
local notation "Gv" => FinitePlaceGL n v
local notation "Vπ" => UnramifiedPrincipalSeriesSpace v α
local notation "C" => flagCell (F := Fv) L
local notation "μ" => inversionUnipotentHaar v L
local notation "w₀" => Gn.perm Fv L


def openInclusion (ψ : Nv →* ℂˣ) : Representation.IntertwiningMap (openCellSeries v α ψ) (twistedSeries v α ψ) :=
  ⟨(openCellSpace v α).subtype,fun _ => rfl⟩

/-- The native map on coinvariants induced by the actual support inclusion. -/
def openCoinvariantMap (ψ : Nv →* ℂˣ) :
    Coinvariants (openCellSeries v α ψ) →ₗ[ℂ]
      Coinvariants (G := Nv) (V := Vπ) (twistedSeries v α ψ) := by
  exact @Coinvariants.map ℂ Nv ↥(openCellSpace v α) Vπ
    inferInstance inferInstance (openCellSpaceAddCommGroup v α) (openCellSpace v α).module
    inferInstance inferInstance (openCellSeries v α ψ) (twistedSeries v α ψ) (openInclusion v α ψ)

theorem openCoinvariantMap_mk (ψ : Nv →* ℂˣ) (f : ↥(openCellSpace v α)) :
    openCoinvariantMap v α ψ (Coinvariants.mk (openCellSeries v α ψ) f) =
      Coinvariants.mk (V := Vπ) (twistedSeries v α ψ) f.val := rfl

set_option maxHeartbeats 450000 in
theorem openInclusion_coinvariants_injective (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) :
    Function.Injective (openCoinvariantMap v α ψ) :=
  coinvariants_map_injective (fun m => (unipotentLevel v m).toSubgroup)
    (unipotentLevel_monotone v) (unipotentLevel_isCompact v)
    (fun u => (eventually_mem_unipotentLevel v u).exists)
    (openCellSeries_isSmooth v α ψ hψ) (twistedSeries_smooth v α ψ hψ)
    (openInclusion v α ψ) Subtype.val_injective

private theorem coinvariantMap_surjective_of_representatives
    {G A B : Type*} [Group G] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] {σ : Representation ℂ G A} {τ : Representation ℂ G B}
    (i : σ.IntertwiningMap τ)
    (h : ∀ b : B, ∃ a : A, Coinvariants.mk τ (i a) = Coinvariants.mk τ b) :
    Function.Surjective (Coinvariants.map σ τ i) := by
  intro z
  obtain ⟨y,rfl⟩ := Coinvariants.mk_surjective τ z
  obtain ⟨x,hx⟩ := h y
  exact ⟨Coinvariants.mk σ x,hx⟩

theorem openInclusion_coinvariants_surjective (ψ : Nv →* ℂˣ) (hψ : SmoothGeneric ψ) :
    Function.Surjective (openCoinvariantMap v α ψ) := by
  apply coinvariantMap_surjective_of_representatives (G := Nv) (A := ↥(openCellSpace v α))
    (B := Vπ) (openInclusion v α ψ)
  intro f
  obtain ⟨z,hz,hs⟩ := exists_openCell_representative v α ψ hψ f
  exact ⟨⟨z,(mem_supportedSpace_iff v α C z).mpr hs⟩,hz⟩

/-- Haar functional on the twisted coinvariant quotient of the compactly
supported open cell. -/
def openCellJacquetLift (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) :
    Coinvariants (openCellSeries v α ψ) →ₗ[ℂ] ℂ :=
  Coinvariants.lift (openCellSeries v α ψ) (jacquetIntegral v α ψ hψ)
    (fun a => LinearMap.ext (jacquetIntegral_invariant v α ψ hψ a))

private theorem eval_zero_outside_subgroup (ψ : Nv →* ℂˣ) (J : Subgroup Nv) (f z : ↥(openCellSpace v α))
    (hz : z ∈ Submodule.span ℂ (Set.range fun a : J => (openCellSeries v α ψ) a.val f))
    (hf : ∀ u : Nv, u ∉ J → value v α (w₀ * u.val⁻¹) f.val = 0)
    (u : Nv) (hu : u ∉ J) : value v α (w₀ * u.val⁻¹) z.val = 0 := by
  let F : ↥(openCellSpace v α) →ₗ[ℂ] ℂ := value v α (w₀ * u.val⁻¹) ∘ₗ (openCellSpace v α).subtype
  have hspan : Submodule.span ℂ (Set.range fun a : J => (openCellSeries v α ψ) a.val f) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change value v α (w₀ * u.val⁻¹) ((twistedSeries v α ψ) a.val f.val) = 0
    rw [twistedSeries_value]
    have hnot : (a.val : Nv)⁻¹ * u ∉ J := by
      intro h
      exact hu (by simpa only [← mul_assoc,mul_inv_cancel,one_mul] using J.mul_mem a.prop h)
    have hzero := hf _ hnot
    rw [Subgroup.coe_mul,Subgroup.coe_inv,_root_.mul_inv_rev,inv_inv,← mul_assoc] at hzero
    rw [hzero,mul_zero]
  exact hspan hz

private theorem openCell_seed_invariant_value (ψ : Nv →* ℂˣ) (z : ↥(openCellSpace v α)) (u : Nv) (hfix : (openCellSeries v α ψ) u⁻¹ z = z) :
    jacquetIntegrand v α ψ z u = value v α w₀ z.val := by
  have he := congrArg (fun t : ↥(openCellSpace v α) => value v α w₀ t.val) hfix
  change value v α w₀ ((twistedSeries v α ψ) u⁻¹ z.val) = value v α w₀ z.val at he
  rw [twistedSeries_value,map_inv,inv_inv,Subgroup.coe_inv] at he
  exact he

private theorem openCell_eq_zero_of_weighted_values (ψ : Nv →* ℂˣ) (z : ↥(openCellSpace v α))
    (hz : ∀ u : Nv, jacquetIntegrand v α ψ z u = 0) : z = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change value v α g z.val = 0
  by_cases hg : leftFlag g ∈ C
  · let q : C := ⟨leftFlag g,hg⟩
    obtain ⟨u,hu⟩ := (longestOrbitHomeomorph (n := n) v).surjective q
    have he : leftFlag (w₀*u.val⁻¹) = leftFlag g :=
      (longestOrbitHomeomorph_val v u).symm.trans (congrArg Subtype.val hu)
    by_contra hne
    exact (mul_ne_zero (ψ u).ne_zero
      ((value_ne_zero_iff_leftFlag_eq v α z.val he).mpr hne)) (hz u)
  · exact z.property g hg

theorem openCellJacquetLift_injective (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) :
    Function.Injective (openCellJacquetLift v α ψ hψ) := by
  intro a b hab
  suffices hker : ∀ x : Coinvariants (openCellSeries v α ψ), openCellJacquetLift v α ψ hψ x = 0 → x = 0 by
    exact sub_eq_zero.mp (hker (a-b) (by rw [map_sub,hab,sub_self]))
  clear a b hab
  intro x hx
  obtain ⟨f,rfl⟩ := Coinvariants.mk_surjective (openCellSeries v α ψ) x
  obtain ⟨m,hm⟩ := exists_unipotentLevel_of_compact v
    (openCell_support_eq_compact_preimage v α f)
  let J : Subgroup Nv := (unipotentLevel v m).toSubgroup
  have hc : IsCompact (J : Set Nv) := unipotentLevel_isCompact v m
  have ho : IsOpen (J : Set Nv) := (unipotentLevel v m).isOpen
  have hf (u : Nv) (hu : u ∉ J) : value v α (w₀*u.val⁻¹) f.val = 0 :=
    not_not.mp (fun he => hu (hm he))
  obtain ⟨z,hz,hmk,hfix⟩ := exists_compact_average (openCellSeries v α ψ)
    (openCellSeries_isSmooth v α ψ hψ) J hc f
  have hI : jacquetIntegral v α ψ hψ z = 0 :=
    (congrArg (openCellJacquetLift v α ψ hψ) hmk).trans hx
  have hfun : jacquetIntegrand v α ψ z =
      (J : Set Nv).indicator (fun _ => value v α w₀ z.val) := by
    funext u
    by_cases hu : u ∈ J
    · rw [Set.indicator_of_mem hu]
      exact openCell_seed_invariant_value v α ψ z u (hfix (⟨u,hu⟩ : J)⁻¹)
    · rw [Set.indicator_of_notMem hu]
      unfold jacquetIntegrand
      rw [eval_zero_outside_subgroup v α ψ J f z hz hf u hu,mul_zero]
  change (∫ u, jacquetIntegrand v α ψ z u ∂μ) = 0 at hI
  rw [hfun,integral_indicator_const _ ho.measurableSet] at hI
  have hpos : 0 < μ (J : Set Nv) := ho.measure_pos μ ⟨1,J.one_mem⟩
  have hne : Measure.real μ (J : Set Nv) ≠ 0 :=
    ne_of_gt (ENNReal.toReal_pos (ne_of_gt hpos) hc.measure_lt_top.ne)
  have hval : value v α w₀ z.val = 0 := (smul_eq_zero.mp hI).resolve_left hne
  have hz0 : z = 0 := openCell_eq_zero_of_weighted_values v α ψ z (by simp [hfun,hval])
  rw [← hmk,hz0,map_zero]

theorem openCellJacquetLift_surjective (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) :
    Function.Surjective (openCellJacquetLift v α ψ hψ) := by
  intro z
  let f := seedVector v α ψ hψ
  let c := jacquetIntegral v α ψ hψ f
  have hc : c ≠ 0 := seedVector_integral_ne_zero v α ψ hψ
  refine ⟨Coinvariants.mk (openCellSeries v α ψ) ((z*c⁻¹) • f),?_⟩
  change jacquetIntegral v α ψ hψ ((z*c⁻¹) • f) = z
  rw [map_smul,smul_eq_mul,show jacquetIntegral v α ψ hψ f = c from rfl,
    mul_assoc,inv_mul_cancel₀ hc,mul_one]

def openCellCoinvariantEquiv (ψ : Nv →* ℂˣ) (hψ : SmoothGeneric ψ) :
    Coinvariants (openCellSeries v α ψ) ≃ₗ[ℂ]
      Coinvariants (G := Nv) (V := Vπ) (twistedSeries v α ψ) :=
  LinearEquiv.ofBijective (openCoinvariantMap v α ψ)
    ⟨openInclusion_coinvariants_injective v α ψ hψ.1,
      openInclusion_coinvariants_surjective v α ψ hψ⟩

def openCellJacquetEquiv (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) :
    Coinvariants (openCellSeries v α ψ) ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (openCellJacquetLift v α ψ hψ)
    ⟨openCellJacquetLift_injective v α ψ hψ,openCellJacquetLift_surjective v α ψ hψ⟩

/-- Minimal-parabolic Rodier uniqueness for the actual normalized
unramified principal series, including reducible inducing parameters. The
isomorphism is characterized by Haar integration on the open cell. -/
def whittakerCoinvariantsEquiv (ψ : Nv →* ℂˣ) (hψ : SmoothGeneric ψ) :
    Coinvariants (G := Nv) (V := Vπ) (twistedSeries v α ψ) ≃ₗ[ℂ] ℂ :=
  (openCellCoinvariantEquiv v α ψ hψ).symm.trans (openCellJacquetEquiv v α ψ hψ.1)

theorem whittakerCoinvariantsEquiv_openCell (ψ : Nv →* ℂˣ) (hψ : SmoothGeneric ψ) (f : ↥(openCellSpace v α)) :
    whittakerCoinvariantsEquiv v α ψ hψ (Coinvariants.mk (G := Nv) (V := Vπ) (twistedSeries v α ψ) f.val) =
      jacquetIntegral v α ψ hψ.1 f := by
  rw [← openCoinvariantMap_mk v α ψ f]
  change openCellJacquetEquiv v α ψ hψ.1 ((openCellCoinvariantEquiv v α ψ hψ).symm
    (openCellCoinvariantEquiv v α ψ hψ (Coinvariants.mk (openCellSeries v α ψ) f))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
