module
public import TruthMines.Results.ParityExtensionBarrier.Statement.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A vector maximizing evaluation rank restricts all operators annihilating it. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.ParityExtensionBarrier
noncomputable section

open Module
variable {n : ℕ} {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open LinearMap Filter Topology

omit [FiniteDimensional ℝ E] in
public theorem maximum_at (T : F →ₗ[ℝ] E →ₗ[ℝ] E) (W : Submodule ℝ E) :
    ∃ y ∈ W, ∀ z ∈ W, finrank ℝ (range (T.flip z)) ≤ finrank ℝ (range (T.flip y)) := by
  let f := fun x => finrank ℝ (range (T.flip x))
  have hb : BddAbove (f '' (W : Set E)) := by
    refine ⟨finrank ℝ F, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact finrank_range_le (T.flip z)
  obtain ⟨y, hy, he⟩ := Nat.sSup_mem (s := f '' (W : Set E))
    ⟨f 0, 0, W.zero_mem, rfl⟩ hb
  exact ⟨y, hy, fun z hz => show f z ≤ f y by rw [he]; exact le_csSup hb ⟨z,hz,rfl⟩⟩

omit [FiniteDimensional ℝ E] in
private theorem basis_preimage (g : F →ₗ[ℝ] E) :
    ∃ p : Fin (finrank ℝ (range g)) → F, LinearIndependent ℝ (fun i => g (p i)) := by
  let b := finBasis ℝ (range g)
  choose p hp using fun i => (b i).property
  refine ⟨p, ?_⟩
  have he : (fun i => g (p i)) = (range g).subtype ∘ b := funext hp
  rw [he]
  exact b.linearIndependent.map' _ (Submodule.ker_subtype _)

omit [FiniteDimensional ℝ E] in
private theorem perturb {r : ℕ} (T : F →ₗ[ℝ] E →ₗ[ℝ] E) (p : Fin r → F)
    (y z : E) {a : F} (ha : T a y = 0)
    (hi : LinearIndependent ℝ (fun i : Option (Fin r) => i.casesOn' (T a z) (fun j => T (p j) y))) :
    ∃ t : ℝ, r + 1 ≤ finrank ℝ (range (T.flip (y + t • z))) := by
  let f : ℝ → Option (Fin r) → E := fun t i => i.casesOn' (T a z) (fun j => T (p j) (y + t • z))
  have h₀ : LinearIndependent ℝ (f 0) := by simpa only [f, zero_smul, add_zero] using hi
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    cases i with
    | none => exact continuous_const
    | some j =>
      change Continuous fun t : ℝ => T (p j) (y + t • z)
      simp only [map_add, map_smul]
      exact continuous_const.add (continuous_id.smul continuous_const)
  have hg : ∀ᶠ t in 𝓝[≠] (0:ℝ), LinearIndependent ℝ (f t) :=
    ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually h₀.eventually
  have hne : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, ht, hli⟩ := (hne.and hg).exists
  have ht' : t ≠ 0 := ht
  have hm (i : Option (Fin r)) : f t i ∈ range (T.flip (y + t • z)) := by
    cases i with
    | none =>
      refine ⟨t⁻¹ • a, ?_⟩
      change T (t⁻¹ • a) (y + t • z) = T a z
      rw [map_smul, LinearMap.smul_apply, map_add, ha, zero_add, map_smul, inv_smul_smul₀ ht']
    | some i => exact ⟨p i, rfl⟩
  let g : Option (Fin r) → range (T.flip (y + t • z)) := fun i => ⟨f t i,hm i⟩
  have hg' : LinearIndependent ℝ g := LinearIndependent.of_comp
    (range (T.flip (y + t • z))).subtype hli
  exact ⟨t, by simpa using hg'.fintype_card_le_finrank⟩

omit [FiniteDimensional ℝ E] in
public theorem small_on_sector (T : F →ₗ[ℝ] E →ₗ[ℝ] E) (W : Submodule ℝ E) {y : E}
    (hy : y ∈ W)
    (hmax : ∀ z ∈ W, finrank ℝ (range (T.flip z)) ≤ finrank ℝ (range (T.flip y)))
    {a : F} (ha : T a y = 0) :
    finrank ℝ (W.map (T a)) ≤ finrank ℝ F := by
  have hs : W.map (T a) ≤ range (T.flip y) := by
    rintro _ ⟨z,hz,rfl⟩
    by_contra hbad
    obtain ⟨p,hp⟩ := basis_preimage (T.flip y)
    have hv : T a z ∉ Submodule.span ℝ (Set.range (fun i => T.flip y (p i))) := by
      refine fun hv => hbad (Submodule.span_le.mpr ?_ hv)
      rintro _ ⟨i,rfl⟩
      exact ⟨p i,rfl⟩
    have hi := hp.option hv
    obtain ⟨t,ht⟩ := perturb T p y z ha hi
    exact (Nat.not_succ_le_self _) (ht.trans (hmax _ (W.add_mem hy (W.smul_mem t hz))))
  exact (Submodule.finrank_mono hs).trans (finrank_range_le (T.flip y))

end
end TruthMines.Results.ParityExtensionBarrier
