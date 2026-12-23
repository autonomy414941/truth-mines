module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Finite-dimensional unitary coefficient reduction

An invariant orthogonal complement gives a dimension-decreasing
decomposition of each coefficient. This is the complete reducibility
step needed to span the original matrix words by irreducible coefficients.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph.RepCoeff

universe u v
variable {G : Type u} [Group G] [TopologicalSpace G]

def PreservesInner {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : Representation ℂ G H) : Prop :=
  ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ

def ContinuousOrbits {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : Representation ℂ G H) : Prop :=
  ∀ v : H, Continuous (fun g => ρ g v)

def coefficient {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : Representation ℂ G H) (hρ : ContinuousOrbits ρ) (x y : H) : C(G, ℂ) :=
  ⟨fun g => ⟪x, ρ g y⟫_ℂ, continuous_const.inner (hρ y)⟩

section InvariantComplement

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ρ : Representation ℂ G H} (hρ : PreservesInner ρ)

def orthogonalSubrepresentation (S : Subrepresentation ρ) :
    Subrepresentation ρ where
  toSubmodule := S.toSubmoduleᗮ
  apply_mem_toSubmodule g v hv := by
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro y hy
    have hgy : ρ g⁻¹ y ∈ S.toSubmodule := S.apply_mem_toSubmodule g⁻¹ hy
    have hgy' : ρ g (ρ g⁻¹ y) = y := by
      change (ρ g * ρ g⁻¹) y = y
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    calc
      ⟪y, ρ g v⟫_ℂ = ⟪ρ g (ρ g⁻¹ y), ρ g v⟫_ℂ := by rw [hgy']
      _ = ⟪ρ g⁻¹ y, v⟫_ℂ := hρ g _ _
      _ = 0 := hv _ hgy

include hρ in
omit [TopologicalSpace G] in
theorem subrepresentation_preservesInner (S : Subrepresentation ρ) :
    PreservesInner S.toRepresentation := by
  intro g x y
  change ⟪ρ g x.val, ρ g y.val⟫_ℂ = ⟪x.val, y.val⟫_ℂ
  exact hρ g _ _

theorem subrepresentation_continuousOrbits (hc : ContinuousOrbits ρ)
    (S : Subrepresentation ρ) : ContinuousOrbits S.toRepresentation := by
  intro v
  exact (hc v.val).subtype_mk (fun g => S.apply_mem_toSubmodule g v.prop)

variable [FiniteDimensional ℂ H]

private def projectSubrepresentation (S : Subrepresentation ρ) (x : H) :
    S.toSubmodule := S.toSubmodule.orthogonalProjectionOnto x

private def projectComplement (S : Subrepresentation ρ) (x : H) :
    (orthogonalSubrepresentation hρ S).toSubmodule :=
  ⟨x - (projectSubrepresentation S x : H), by
    change x - (S.toSubmodule.orthogonalProjectionOnto x : H) ∈ S.toSubmoduleᗮ
    simp [Submodule.coe_orthogonalProjectionOnto_apply]⟩

omit [TopologicalSpace G] in
private theorem project_add (S : Subrepresentation ρ) (x : H) :
    (projectSubrepresentation S x : H) + (projectComplement hρ S x : H) = x := by
  change (projectSubrepresentation S x : H) + (x - projectSubrepresentation S x) = x
  abel

private theorem coefficient_eq_add_orthogonal (hc : ContinuousOrbits ρ)
    (S : Subrepresentation ρ) (x y : H) :
    coefficient ρ hc x y =
      coefficient S.toRepresentation (subrepresentation_continuousOrbits hc S)
        (projectSubrepresentation S x) (projectSubrepresentation S y) +
      coefficient (orthogonalSubrepresentation hρ S).toRepresentation
        (subrepresentation_continuousOrbits hc (orthogonalSubrepresentation hρ S))
        (projectComplement hρ S x) (projectComplement hρ S y) := by
  ext g
  let xS := projectSubrepresentation S x
  let xT := projectComplement hρ S x
  let yS := projectSubrepresentation S y
  let yT := projectComplement hρ S y
  change ⟪x, ρ g y⟫_ℂ = ⟪xS.val, ρ g yS.val⟫_ℂ + ⟪xT.val, ρ g yT.val⟫_ℂ
  have hz1 : ⟪xS.val, ρ g yT.val⟫_ℂ = 0 :=
    S.toSubmodule.inner_right_of_mem_orthogonal xS.prop
      ((orthogonalSubrepresentation hρ S).apply_mem_toSubmodule g yT.prop)
  have hz2 : ⟪xT.val, ρ g yS.val⟫_ℂ = 0 :=
    S.toSubmodule.inner_left_of_mem_orthogonal (S.apply_mem_toSubmodule g yS.prop) xT.prop
  calc
    ⟪x, ρ g y⟫_ℂ = ⟪xS.val + xT.val, ρ g (yS.val + yT.val)⟫_ℂ := by
      rw [show xS.val + xT.val = x from project_add hρ S x,
        show yS.val + yT.val = y from project_add hρ S y]
    _ = _ := by simp only [map_add, inner_add_left, inner_add_right, hz1, hz2, add_zero, zero_add]

end InvariantComplement

/-- Unitarity ensures it suffices to check irreducibles, without assuming complete reducibility. -/
theorem coefficient_mem_of_irreducibles
    (A : Submodule ℂ C(G, ℂ))
    (hA : ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (ρ : Representation ℂ G H) (_hρ : PreservesInner ρ) (hc : ContinuousOrbits ρ),
      Representation.IsIrreducible ρ → ∀ x y, coefficient ρ hc x y ∈ A)
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (ρ : Representation ℂ G H) (hρ : PreservesInner ρ) (hc : ContinuousOrbits ρ) (x y : H) :
    coefficient ρ hc x y ∈ A := by
  have hN : ∀ n : ℕ, ∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
        [FiniteDimensional ℂ K], Module.finrank ℂ K = n →
      ∀ (σ : Representation ℂ G K), PreservesInner σ → ∀ (hs : ContinuousOrbits σ) x' y',
        coefficient σ hs x' y' ∈ A := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro K _ _ _ hn σ hσ hs x' y'
      classical
      by_cases hK : Nontrivial K
      · have := hK
        by_cases hSimple : ∀ S : Subrepresentation σ, S = ⊥ ∨ S = ⊤
        · have hb : (⊥ : Subrepresentation σ) ≠ ⊤ := by
            intro h
            exact bot_ne_top (congrArg Subrepresentation.toSubmodule h)
          have hir : Representation.IsIrreducible σ :=
            { toNontrivial := ⟨⟨⊥, ⊤, hb⟩⟩
              eq_bot_or_eq_top := hSimple }
          exact hA K σ hσ hs hir x' y'
        · push Not at hSimple
          obtain ⟨S, hSbot, hStop⟩ := hSimple
          let T := orthogonalSubrepresentation hσ S
          have hSbot' : S.toSubmodule ≠ ⊥ :=
            fun h => hSbot (Subrepresentation.toSubmodule_injective h)
          have hStop' : S.toSubmodule ≠ ⊤ :=
            fun h => hStop (Subrepresentation.toSubmodule_injective h)
          have hTtop' : T.toSubmodule ≠ ⊤ :=
            fun h => hSbot' ((S.toSubmodule.orthogonal_eq_top_iff).mp h)
          have hDS : Module.finrank ℂ S.toSubmodule < n := hn ▸ Submodule.finrank_lt hStop'
          have hDT : Module.finrank ℂ T.toSubmodule < n := hn ▸ Submodule.finrank_lt hTtop'
          rw [coefficient_eq_add_orthogonal hσ hs S]
          apply A.add_mem
          · exact ih _ hDS S.toSubmodule rfl S.toRepresentation
              (subrepresentation_preservesInner hσ S) (subrepresentation_continuousOrbits hs S) _ _
          · exact ih _ hDT T.toSubmodule rfl T.toRepresentation
              (subrepresentation_preservesInner hσ T) (subrepresentation_continuousOrbits hs T) _ _
      · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
        have hx : x' = 0 := Subsingleton.elim _ _
        rw [hx]
        convert A.zero_mem using 1
        ext g
        simp [coefficient]
  exact hN _ H rfl ρ hρ hc x y

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph.RepCoeff
