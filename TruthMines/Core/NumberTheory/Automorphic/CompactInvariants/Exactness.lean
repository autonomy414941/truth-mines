module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TruthMines.Core.NumberTheory.Automorphic.Spherical

/-!
# Exactness of compact fixed vectors in smooth representations

The compact-subgroup fixed vector operation preserves short exact sequences of
smooth complex representations. The proof extends Casselman's exactness
theorem for compact open subgroups to arbitrary compact subgroups, using
the existing Mathlib invariant functor.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

open Representation CategoryTheory

universe uG uV

variable {G : Type uG} {V W U : Type uV} [Group G]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {τ : Representation ℂ G U}

/-- The existing invariant-vector functor applied after restricting to a subgroup. -/
def fixedVectorMap (H : Subgroup G) (f : ρ.IntertwiningMap σ) :
    (Representation.invariants (ρ.comp H.subtype)) →ₗ[ℂ] (Representation.invariants (σ.comp H.subtype)) :=
  ((Rep.invariantsFunctor ℂ H).map ((Rep.resFunctor H.subtype).map (Rep.ofHom f : Rep.of ρ ⟶ Rep.of σ))).hom

@[simp] theorem fixedVectorMap_apply_val (H : Subgroup G) (f : ρ.IntertwiningMap σ)
    (x : (Representation.invariants (ρ.comp H.subtype))) : (fixedVectorMap H f x).val = f x.val := rfl

/-- The full short-exact-sequence comparison for the invariant functor. -/
def CompactFixedVectorExactness (H : Subgroup G) (f : ρ.IntertwiningMap σ)
    (g : σ.IntertwiningMap τ) : Prop :=
  Function.Injective f → Function.Exact f g → Function.Surjective g →
    Function.Injective (fixedVectorMap H f) ∧
    Function.Exact (fixedVectorMap H f) (fixedVectorMap H g) ∧
    Function.Surjective (fixedVectorMap H g)



/-- Admissibility of a smooth complex representation is finite-dimensionality
of the fixed-vector spaces of every compact open subgroup. Smoothness itself
is the separate existing predicate `IsSmooth`. -/
abbrev IsAdmissible [TopologicalSpace G] (ρ : Representation ℂ G V) : Prop :=
  ∀ (J : Subgroup G), IsCompact (J : Set G) → IsOpen (J : Set G) →
    Module.Finite ℂ ↥(Representation.invariants (ρ.comp J.subtype))

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- A smooth vector has locally constant orbit on any subgroup. -/
theorem orbit_isLocallyConstant (H : Subgroup G) (hρ : IsSmooth ρ) (x : V) :
    IsLocallyConstant (fun h : H => ρ h.val x) := by
  apply (IsLocallyConstant.iff_isOpen_fiber_apply).2
  intro h
  have he : (fun k : H => ρ k.val x) ⁻¹' {ρ h.val x} =
      (fun k : H => h.val⁻¹ * k.val) ⁻¹' {a : G | ρ a x = x} := by
    ext k
    change ρ k.val x = ρ h.val x ↔ ρ (h.val⁻¹ * k.val) x = x
    rw [map_mul, Module.End.mul_apply, ρ.inv_apply_eq_iff]
  rw [he]
  exact (hρ x).preimage (continuous_const.mul continuous_subtype_val)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem map_orbit (H : Subgroup G) (x : V) (h : H) (s : Finset V)
    (hs : ∀ y, y ∈ s ↔ ∃ k : H, ρ k.val x = y) :
    s.map (⟨ρ h.val, (ρ.apply_bijective h.val).1⟩ : V ↪ V) = s := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨k, rfl⟩ := (hs z).1 hz
    refine (hs _).2 ⟨h * k, ?_⟩
    change ρ (h.val * k.val) x = ρ h.val (ρ k.val x)
    rw [map_mul]
    rfl
  · intro hy
    obtain ⟨k, rfl⟩ := (hs y).1 hy
    refine Finset.mem_map.2 ⟨ρ (h⁻¹ * k).val x, (hs _).2 ⟨_, rfl⟩, ?_⟩
    change ρ h.val (ρ (h.val⁻¹ * k.val) x) = ρ k.val x
    simp [map_mul, Module.End.mul_apply]

/-- A fixed vector in the image of an intertwiner from a smooth representation
has a fixed preimage under every compact subgroup. -/
theorem exists_fixed_preimage (H : Subgroup G) (hH : IsCompact (H : Set G))
    (f : ρ.IntertwiningMap σ) (hρ : IsSmooth ρ)
    (y : Representation.invariants (σ.comp H.subtype)) (x : V) (hx : f x = y.val) :
    ∃ z : Representation.invariants (ρ.comp H.subtype), fixedVectorMap H f z = y := by
  classical
  let : CompactSpace H := isCompact_iff_compactSpace.1 hH
  let s := (orbit_isLocallyConstant H hρ x).range_finite.toFinset
  have hs (v : V) : v ∈ s ↔ ∃ h : H, ρ h.val x = v := Set.Finite.mem_toFinset _
  have hs0 : s.Nonempty := ⟨x, (hs x).2 ⟨1, by simp⟩⟩
  let z : V := (s.card : ℂ)⁻¹ • ∑ v ∈ s, v
  have hz : z ∈ Representation.invariants (ρ.comp H.subtype) := by
    intro h
    let e : V ↪ V := ⟨ρ h.val, (ρ.apply_bijective h.val).1⟩
    have hsum : ∑ v ∈ s, ρ h.val v = ∑ v ∈ s, v := calc
      _ = ∑ v ∈ s.map e, v := by
        rw [Finset.sum_map]
        rfl
      _ = _ := by rw [map_orbit H x h s hs]
    change ρ h.val z = z
    dsimp only [z]
    rw [map_smul, map_sum, hsum]
  refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
  rw [fixedVectorMap_apply_val]
  have hvalue (v : V) (hv : v ∈ s) : f v = y.val := by
    obtain ⟨h, rfl⟩ := (hs v).1 hv
    rw [f.isIntertwining, hx]
    exact y.property h
  have hsum : ∑ v ∈ s, f.toLinearMap v = s.card • y.val := by
    calc
      _ = ∑ _v ∈ s, y.val := Finset.sum_congr rfl fun v hv => hvalue v hv
      _ = _ := by simp
  have hc : (s.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hs0)
  change f.toLinearMap z = y.val
  dsimp only [z]
  rw [map_smul, map_sum, hsum, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Exactness of compact fixed vectors, extending Casselman's compact-open
theorem to arbitrary compact subgroups. Only the middle representation is
required to be smooth. -/
theorem compactFixedVectorExactness (H : Subgroup G) (hH : IsCompact (H : Set G))
    (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap τ) (hσ : IsSmooth σ) :
    CompactFixedVectorExactness H f g := by
  intro hf hfg hg
  refine ⟨?_, ?_, ?_⟩
  · intro v v' hv
    exact Subtype.ext (hf (by simpa only [fixedVectorMap_apply_val] using congrArg Subtype.val hv))
  · intro y
    constructor
    · intro hy
      have hy' : g y.val = 0 := by
        simpa only [fixedVectorMap_apply_val, Submodule.coe_zero] using congrArg Subtype.val hy
      obtain ⟨x, hx⟩ := (hfg y.val).1 hy'
      have hxFixed : x ∈ Representation.invariants (ρ.comp H.subtype) := by
        intro k
        apply hf
        change f (ρ k.val x) = f x
        have hk : σ k.val y.val = y.val := y.property k
        rw [f.isIntertwining, hx, hk]
      exact ⟨⟨x, hxFixed⟩, Subtype.ext (by simpa only [fixedVectorMap_apply_val] using hx)⟩
    · rintro ⟨x, rfl⟩
      apply Subtype.ext
      rw [fixedVectorMap_apply_val, fixedVectorMap_apply_val]
      exact (hfg (f x.val)).2 ⟨x.val, rfl⟩
  · intro y
    obtain ⟨x, hx⟩ := hg y.val
    exact exists_fixed_preimage H hH g hσ y x hx

end TruthMines.Core.NumberTheory.Automorphic
