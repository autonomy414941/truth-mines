module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.CompactCoinvariants

/-!
# Character localization for the genuine mirabolic Whittaker test space

The compact averaging theorem already available in the smooth
representation API gives an exact cutoff on Whittaker row coordinates.
No integration into a non-topologized representation space is needed.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Representation

variable {G H V W : Type*} [Group G] [TopologicalSpace G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A compact-subgroup character cutoff. A covariant evaluation with
character χ retains its original value; every other covariant evaluation
is zero. The ambient representation and the evaluation need not be finite
dimensional. -/
theorem exists_compact_character_cut (ρ : Representation ℂ G V)
    (hρ : IsSmooth ρ) (ι : H →* G) (hι : Continuous ι)
    (χ : H →* ℂˣ) (hχ : IsOpen (χ.ker : Set H)) (v : V) :
    ∃ w : V, ∀ (η : H →* ℂˣ) (f : V →ₗ[ℂ] W),
      (∀ u x, f (ρ (ι u) x) = (η u).val • f x) →
      (η = χ → f w = f v) ∧ (η ≠ χ → f w = 0) := by
  let τ := ρ.comp ι
  have hτ : IsSmooth τ := fun x => (hρ x).preimage hι
  let σ := SmoothAveraging.inverseCharacterTwist χ τ
  have hσ : IsSmooth σ :=
    SmoothAveraging.isSmooth_inverseCharacterTwist χ τ hχ hτ
  have htop : IsCompact ((⊤ : Subgroup H) : Set H) := by
    simpa only [Subgroup.coe_top] using (isCompact_univ : IsCompact (Set.univ : Set H))
  obtain ⟨w, _, hQ, hfixed⟩ :=
    SmoothAveraging.exists_compact_average σ hσ (⊤ : Subgroup H) htop v
  refine ⟨w, ?_⟩
  intro η f hF
  have heval (u : H) (x : V) :
      f (σ u x) = ((χ u)⁻¹ : ℂˣ).val • ((η u).val • f x) := by
    change f (((χ u)⁻¹ : ℂˣ).val • ρ (ι u) x) = _
    simp only [map_smul, hF]
  constructor
  · intro he
    subst η
    have hf : ∀ u, f ∘ₗ σ u = f := by
      intro u
      apply LinearMap.ext
      intro x
      change f (σ u x) = f x
      rw [heval, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    simpa only [Coinvariants.lift_mk] using
      congrArg (Coinvariants.lift σ f hf) hQ
  · intro he
    have hex : ∃ u, η u ≠ χ u := by
      by_contra! ha
      exact he (MonoidHom.ext ha)
    obtain ⟨u, hu⟩ := hex
    have hk := hfixed (⟨u, trivial⟩ : (⊤ : Subgroup H))
    change σ u w = w at hk
    have hval := (heval u w).symm.trans (congrArg f hk)
    by_contra hn
    have hcomp : ((χ u)⁻¹ : ℂˣ).val * (η u).val = 1 := by
      have hz : (((χ u)⁻¹ : ℂˣ).val * (η u).val - 1) • f w = 0 := by
        rw [sub_smul, one_smul, ← smul_smul, hval, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hn)
    have hunit : (χ u)⁻¹ * η u = 1 := Units.ext hcomp
    apply hu
    calc
      η u = χ u * ((χ u)⁻¹ * η u) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = χ u := by rw [hunit, mul_one]


section Glue

variable {X Y : Type*} [TopologicalSpace Y]

/-- Patch exact row cuts over the compact projection of the support.
Unrestricted overlaps are permitted: each next cut replaces the realized
function on its own open set and leaves it unchanged elsewhere. -/
theorem exists_from_compact_row_cuts (e : V →ₗ[ℂ] (X → W))
    (r : X → Y) (f : X → W) (K : Set Y) (hK : IsCompact K)
    (hzero : ∀ x, r x ∉ K → f x = 0)
    (hlocal : ∀ y ∈ K, ∃ (U : Set Y) (v : V),
      IsOpen U ∧ y ∈ U ∧ (∀ x, r x ∈ U → e v x = f x) ∧
      ∀ w : V, ∃ z : V, ∀ x,
        (r x ∈ U → e z x = e w x) ∧ (r x ∉ U → e z x = 0)) :
    ∃ v : V, e v = f := by
  classical
  have hu : ∀ y : K, ∃ (U : Set Y) (v : V),
      IsOpen U ∧ y.val ∈ U ∧ (∀ x, r x ∈ U → e v x = f x) ∧
      ∀ w : V, ∃ z : V, ∀ x,
        (r x ∈ U → e z x = e w x) ∧ (r x ∉ U → e z x = 0) :=
    fun y => hlocal y.val y.prop
  choose U v hopen hy hmatch hcut using hu
  have hcover : K ⊆ ⋃ y, U y :=
    fun y h => Set.mem_iUnion_of_mem (⟨y, h⟩ : K) (hy ⟨y, h⟩)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen hcover
  have patch (t : Finset K) : ∃ w : V, ∀ x,
      ((∃ y ∈ t, r x ∈ U y) → e w x = f x) ∧
      ((∀ y ∈ t, r x ∉ U y) → e w x = 0) := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨0, fun x => ⟨?_, by simp⟩⟩
      rintro ⟨y, hy, _⟩
      exact (Finset.notMem_empty y hy).elim
    | insert a t ha ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨z, hz⟩ := hcut a (v a - w)
      refine ⟨w + z, fun x => ⟨?_, ?_⟩⟩
      · rintro ⟨y, hyt, hxy⟩
        by_cases hx : r x ∈ U a
        · rw [map_add, Pi.add_apply, (hz x).1 hx, map_sub, Pi.sub_apply, hmatch a x hx]
          abel
        · have hyt' : y ∈ t :=
            (Finset.mem_insert.1 hyt).resolve_left (fun h => hx (h ▸ hxy))
          rw [map_add, Pi.add_apply, (hz x).2 hx, add_zero,
            (hw x).1 ⟨y, hyt', hxy⟩]
      · intro hx
        rw [map_add, Pi.add_apply, (hz x).2 (hx a (Finset.mem_insert_self a t)),
          (hw x).2 (fun y hy => hx y (Finset.mem_insert_of_mem hy)), add_zero]
  obtain ⟨w, hw⟩ := patch s
  refine ⟨w, funext fun x => ?_⟩
  by_cases hx : ∃ y ∈ s, r x ∈ U y
  · exact (hw x).1 hx
  · have hxK : r x ∉ K := by
      intro h
      obtain ⟨y, hy'⟩ := Set.mem_iUnion.1 (hs h)
      obtain ⟨hyS, hr⟩ := Set.mem_iUnion.1 hy'
      exact hx ⟨y, hyS, hr⟩
    rw [(hw x).2 (fun y hy hy' => hx ⟨y, hy, hy'⟩), hzero x hxK]

end Glue

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
