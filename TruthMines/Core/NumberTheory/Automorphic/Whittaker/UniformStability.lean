module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UniformBruhat
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.StableJacquet

/-! # Uniform Stability -/

@[expose] public section

open Filter Matrix Set Topology Representation MeasureTheory

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.UniformJacquet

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

end UniformJacquet
