module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UniformBruhat
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.StableJacquet

/-!
# Uniform stabilization of genuine Jacquet integrals
-/

@[expose] public section

open Filter Matrix Set Topology Representation MeasureTheory

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.UniformJacquet

open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.DoubleCells Whittaker.Exhaustion
open Whittaker.FlagGeometry Whittaker.FlagOrbits Whittaker.FreeOpenOrbit Whittaker.Genericity
open Whittaker.Support Whittaker.SupportFiltration Whittaker.StableJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "Xv" => Flag n Fv
local notation "Cv" => flagCell (F := Fv) L
local notation "μ" => inversionUnipotentHaar v L
local notation "w₀" => Gn.perm Fv L

/-- The inverse image in the open-orbit parameter subgroup is compact,
provided the entire compact subset of the flag lies in that orbit. -/
private theorem longest_compact_preimage {S : Set Xv} (hS : IsCompact S) (hSC : S ⊆ Cv) :
    IsCompact {u : Nv | leftFlag (w₀ * u.val⁻¹) ∈ S} := by
  let e := longestOrbitHomeomorph (n := n) v
  let T : Set ↥Cv := (Subtype.val : ↥Cv → Xv) ⁻¹' S
  have hT : IsCompact T := by
    apply Subtype.isCompact_iff.mpr
    change IsCompact ((Subtype.val : ↥Cv → Xv) '' ((Subtype.val : ↥Cv → Xv) ⁻¹' S))
    rw [Set.image_preimage_eq_of_subset]
    · exact hS
    · simpa only [Subtype.range_coe] using hSC
  have hc : IsCompact (e ⁻¹' T) := e.isCompact_preimage.mpr hT
  convert hc using 1
  ext u
  change _ ↔ (e u).val ∈ S
  rw [longestOrbitHomeomorph_val]
  rfl

variable {I : Type*} (a : I → (Fin n → ℂˣ))

/-- A family of genuine smooth principal-series vectors with one common open
right level has a single stabilizing Jacquet cutoff. No bound on the
inducing parameters is required. -/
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
  let U₁ : Set Nv := {u | leftFlag (w₀*u.val⁻¹) ∈ S}
  have hUc : IsCompact U₁ := longest_compact_preimage v hSc hSC
  obtain ⟨m₁,hm₁⟩ := exists_unipotentLevel_of_compact v hUc
  have hg (m : ℕ) (hm : m₁ ≤ m) (i : I) :
      partialIntegral v (a i) ψ hψ.1 m (z i) = ∫ u, integrand v (a i) ψ (z i) u ∂μ := by
    change (∫ u in ((unipotentLevel v m : OpenSubgroup Nv) : Set Nv),
      integrand v (a i) ψ (z i) u ∂μ) = _
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    have hval : value v (a i) (w₀*u.val⁻¹) (z i) = 0 := by
      by_contra hn
      have hSi : leftFlag (w₀*u.val⁻¹) ∈ flagSupport v (a i) (z i) :=
        (leftFlag_mem_flagSupport v (a i) (z i) (w₀*u.val⁻¹)).mpr hn
      have hU : u ∈ U₁ := mem_iUnion.mpr ⟨i,hSi⟩
      exact hu (unipotentLevel_monotone v hm (hm₁ hU))
    change (ψ u : ℂ)*value v (a i) (w₀*u.val⁻¹) (z i) = 0
    rw [hval,mul_zero]
  refine ⟨max m₀ m₁,fun m hm i => ?_⟩
  let C : ℂ := ∫ u, integrand v (a i) ψ (z i) u ∂μ
  have hC (p : ℕ) (hp : max m₀ m₁ ≤ p) : partialIntegral v (a i) ψ hψ.1 p (f i) = C :=
    (hzq p ((le_max_left _ _).trans hp) i).symm.trans (hg p ((le_max_right _ _).trans hp) i)
  obtain ⟨p,hp,hp'⟩ := ((eventually_ge_atTop (max m₀ m₁)).and
    (whittakerFunctional_eventually_partialIntegral v (a i) ψ hψ.1 hψ (f i))).exists
  exact (hC m hm).trans ((hC p hp).symm.trans hp')

end UniformJacquet
