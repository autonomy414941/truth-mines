module

public import Mathlib.RepresentationTheory.Irreducible
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicStandardTest

/-!
# The compactly induced mirabolic Whittaker representation

The compact subrepresentation is irreducible and is contained in every
nonzero smooth subrepresentation of full algebraic coinduction. The
ambient space is Mathlib coinduction
along the actual upper-unipotent inclusion, with no extra model for
representations or finite completions.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Matrix NumberField Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}

local notation "Fv" => Place.Completion (Place.fin v)

open Representation

/-- The full Whittaker coinduction space on the actual mirabolic. -/
noncomputable abbrev MirabolicWhittakerCoindSpace (n : ℕ) :=
  coindV (mirabolicUnipotentInclusion n Fv)
    (characterRepresentation (upperUnipotentWhittakerCharacter v (n + 1)))

/-- Right translation on the existing coinduction module. -/
noncomputable abbrev mirabolicWhittakerCoind (n : ℕ) :
    Representation ℂ (mirabolicSubgroup (n + 1) Fv) (MirabolicWhittakerCoindSpace v n) :=
  coind (mirabolicUnipotentInclusion n Fv)
    (characterRepresentation (upperUnipotentWhittakerCharacter v (n + 1)))

theorem mirabolicCoind_covariant (f : MirabolicWhittakerCoindSpace v n)
    (u : Gn.N (n + 1) Fv) (p : mirabolicSubgroup (n + 1) Fv) :
    f.val (mirabolicUnipotentInclusion n Fv u * p) =
      (upperUnipotentWhittakerCharacter v (n + 1) u).val * f.val p :=
  f.prop u p

/-- Locally constant functions with genuine compact support modulo the
upper unipotent, inside the full algebraic Whittaker coinduction. -/
def IsMirabolicCompactCoindVector (f : MirabolicWhittakerCoindSpace v n) : Prop :=
  IsLocallyConstant f.val ∧
    ∃ C : Set (mirabolicSubgroup (n + 1) Fv), IsCompact C ∧
      ∀ p, f.val p ≠ 0 → ∃ u : Gn.N (n + 1) Fv, ∃ c ∈ C,
        p = mirabolicUnipotentInclusion n Fv u * c

theorem IsMirabolicCompactCoindVector.levi {f : MirabolicWhittakerCoindSpace v n}
    (hf : IsMirabolicCompactCoindVector v f) :
    IsMirabolicCompactTest v (fun A : Gn n Fv => f.val (mirabolicLevi n Fv A)) := by
  obtain ⟨hloc, C, hC, hs⟩ := hf
  refine ⟨hloc.comp_continuous continuous_mirabolicLevi, ?_, ?_⟩
  · intro u A
    change f.val (mirabolicLevi n Fv (u.val * A)) =
      (upperUnipotentWhittakerCharacter v n u).val * f.val (mirabolicLevi n Fv A)
    rw [map_mul, ← mirabolicUnipotentInclusion_levi u, mirabolicCoind_covariant v,
      upperUnipotentWhittakerCharacter_levi]
  · refine ⟨mirabolicTopLeft '' C, hC.image continuous_mirabolicTopLeft, ?_⟩
    intro A hA
    obtain ⟨u, c, hc, he⟩ := hs (mirabolicLevi n Fv A) hA
    refine ⟨mirabolicUnipotentTopLeft u, mirabolicTopLeft c, ⟨c, hc, rfl⟩, ?_⟩
    change A = mirabolicTopLeft (mirabolicUnipotentInclusion n Fv u) * mirabolicTopLeft c
    simpa only [mirabolicTopLeft_levi, mirabolicTopLeft_mul] using congrArg mirabolicTopLeft he

/-- The compact subrepresentation of the genuine Mathlib coinduction. -/
noncomputable def mirabolicCompactInduced (n : ℕ) :
    Subrepresentation (mirabolicWhittakerCoind v n) where
  toSubmodule :=
    { carrier := {f | IsMirabolicCompactCoindVector v f}
      zero_mem' := by
        refine ⟨IsLocallyConstant.const 0, ∅, isCompact_empty, ?_⟩
        intro p hp
        exact (hp rfl).elim
      add_mem' {f g} hf hg := by
        obtain ⟨hlf, C, hC, hfc⟩ := hf
        obtain ⟨hlg, D, hD, hgc⟩ := hg
        refine ⟨hlf.comp₂ hlg (· + ·), C ∪ D, hC.union hD, ?_⟩
        intro p hp
        change f.val p + g.val p ≠ 0 at hp
        by_cases hfp : f.val p = 0
        · have hgp : g.val p ≠ 0 := by simpa only [hfp, zero_add] using hp
          obtain ⟨u, c, hc, he⟩ := hgc p hgp
          exact ⟨u, c, Set.mem_union_right C hc, he⟩
        · obtain ⟨u, c, hc, he⟩ := hfc p hfp
          exact ⟨u, c, Set.mem_union_left D hc, he⟩
      smul_mem' a f hf := by
        obtain ⟨hloc, C, hC, hs⟩ := hf
        refine ⟨hloc.comp (a • ·), C, hC, ?_⟩
        intro p hp
        apply hs p
        intro h
        apply hp
        change a * f.val p = 0
        rw [h, mul_zero] }
  apply_mem_toSubmodule g {f} hf := by
    obtain ⟨hloc, C, hC, hs⟩ := hf
    refine ⟨hloc.comp_continuous (continuous_id.mul_const g),
      (fun c => c * g⁻¹) '' C, hC.image (continuous_id.mul_const g⁻¹), ?_⟩
    intro p hp
    change f.val (p * g) ≠ 0 at hp
    obtain ⟨u, c, hc, he⟩ := hs (p * g) hp
    refine ⟨u, c * g⁻¹, ⟨c, hc, rfl⟩, ?_⟩
    have he' := congrArg (fun d : mirabolicSubgroup (n + 1) Fv => d * g⁻¹) he
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using he'

theorem isSmooth_of_compactCoind_containment (M : Subrepresentation (mirabolicWhittakerCoind v n))
    (hM : M ≤ mirabolicCompactInduced v n) : IsSmooth (G := mirabolicSubgroup (n + 1) Fv) (V := M.toSubmodule) M.toRepresentation := by
  intro f
  have hf : IsMirabolicCompactCoindVector v f.val := hM f.prop
  obtain ⟨hloc, C, hC, hs⟩ := hf
  obtain ⟨U, hU, hU1, hright⟩ :=
    exists_covariant_compact_right_neighborhood (mirabolicUnipotentInclusion n Fv)
      (upperUnipotentWhittakerCharacter v (n + 1)) f.val.val hloc
      (mirabolicCoind_covariant v f.val) hC hs
  change IsOpen (M.toRepresentation.stabilizer f : Set (mirabolicSubgroup (n + 1) Fv))
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  refine Filter.mem_of_superset (hU.mem_nhds hU1) fun k hk => ?_
  change M.toRepresentation k f = f
  apply Subtype.ext
  apply Subtype.ext
  funext p
  exact hright p k hk

theorem mirabolicCompactInduced_isSmooth :
    IsSmooth (G := mirabolicSubgroup (n + 1) Fv) (V := (mirabolicCompactInduced v n).toSubmodule)
      (mirabolicCompactInduced v n).toRepresentation :=
  isSmooth_of_compactCoind_containment v _ le_rfl

theorem mirabolicCompactInduced_ne_bot : mirabolicCompactInduced v n ≠ ⊥ := by
  let S := (finitePlaceIntegralSubgroup (n + 1) v).comap (mirabolicSubgroup (n + 1) Fv).subtype
  have hSopen : IsOpen (S : Set (mirabolicSubgroup (n + 1) Fv)) :=
    (finitePlaceIntegralSubgroup_isOpen (n + 1) v).preimage continuous_subtype_val
  have hi : IsClosedEmbedding (fun p : mirabolicSubgroup (n + 1) Fv => (p.val : Gn (n + 1) Fv)) :=
    IsClosedEmbedding.subtypeVal (isClosed_mirabolic (n := n) (F := Fv))
  have hScomp : IsCompact (S : Set (mirabolicSubgroup (n + 1) Fv)) :=
    hi.isCompact_preimage (finitePlaceIntegralSubgroup_isCompact (n + 1) v)
  obtain ⟨f, hloc, hcov, hs, h1⟩ :=
    exists_compact_covariant_coset_function (mirabolicUnipotentInclusion n Fv)
      (upperUnipotentWhittakerCharacter v (n + 1)) S hSopen
      (fun u hu => upperUnipotentWhittakerCharacter_integral v u hu)
  let F : MirabolicWhittakerCoindSpace v n := ⟨f, hcov⟩
  have hF : F ∈ mirabolicCompactInduced v n := ⟨hloc, S, hScomp, hs⟩
  intro he
  have hF0 : F ∈ (⊥ : Subrepresentation (mirabolicWhittakerCoind v n)) := by
    rw [← he]
    exact hF
  have hz : F = 0 := (Submodule.mem_bot ℂ).1 hF0
  have hh := congrArg (fun w : MirabolicWhittakerCoindSpace v n => w.val 1) hz
  change f 1 = 0 at hh
  exact one_ne_zero (h1.symm.trans hh)

/-- Every nonzero smooth subrepresentation of the actual Whittaker
coinduction contains the entire compact induction. -/
theorem mirabolicCompactInduced_le_of_smooth_ne_bot
    (M : Subrepresentation (mirabolicWhittakerCoind v n))
    (hM : IsSmooth (G := mirabolicSubgroup (n + 1) Fv) (V := M.toSubmodule) M.toRepresentation) (hne : M ≠ ⊥) :
    mirabolicCompactInduced v n ≤ M := by
  have hne' : M.toSubmodule ≠ ⊥ := fun h => hne (Subrepresentation.toSubmodule_injective h)
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne'
  have hng : ∃ p, g.val p ≠ 0 := by
    by_contra! h
    exact hg0 (Subtype.ext (funext h))
  obtain ⟨p, hp⟩ := hng
  let l : M.toSubmodule →ₗ[ℂ] ℂ :=
    { toFun := fun f => f.val.val 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hn : l ≠ 0 := by
    intro he
    let g' : M.toSubmodule :=
      ⟨mirabolicWhittakerCoind v n p g, M.apply_mem_toSubmodule p hg⟩
    have he' := DFunLike.congr_fun he g'
    change g.val (1 * p) = 0 at he'
    exact hp (by simpa only [one_mul] using he')
  have hl : IsMirabolicWhittakerFunctional (V := M.toSubmodule) v M.toRepresentation l := by
    intro u f
    change f.val.val (1 * mirabolicUnipotentInclusion n Fv u) =
      (upperUnipotentWhittakerCharacter v (n + 1) u).val * f.val.val 1
    simpa only [one_mul, mul_one] using mirabolicCoind_covariant v f.val u 1
  intro F hF
  obtain ⟨w, hw⟩ := mirabolicCompactTestRealization_all (V := M.toSubmodule) v n
    M.toRepresentation hM l hn hl _
    (IsMirabolicCompactCoindVector.levi v hF)
  have hlevi (A : Gn n Fv) : w.val.val (mirabolicLevi n Fv A) = F.val (mirabolicLevi n Fv A) := by
    have hh := congrFun hw A
    change w.val.val (1 * mirabolicLevi n Fv A) = _ at hh
    simpa only [one_mul] using hh
  have hw' : w.val = F :=
    Subtype.ext (eq_of_mirabolic_covariant_eq_levi (upperUnipotentWhittakerCharacter v (n + 1))
      (f := w.val.val) (g := F.val)
      (mirabolicCoind_covariant v w.val) (mirabolicCoind_covariant v F) hlevi)
  exact hw' ▸ w.prop

/-- The actual compactly induced representation is irreducible and
essential among the smooth subrepresentations of Whittaker induction. -/
theorem mirabolicCompactInduced_essential_socle :
    mirabolicCompactInduced v n ≠ ⊥ ∧
      (∀ M ≤ mirabolicCompactInduced v n, M ≠ ⊥ → M = mirabolicCompactInduced v n) ∧
      (∀ M : Subrepresentation (mirabolicWhittakerCoind v n),
        IsSmooth (G := mirabolicSubgroup (n + 1) Fv) (V := M.toSubmodule) M.toRepresentation → M ≠ ⊥ → mirabolicCompactInduced v n ≤ M) := by
  refine ⟨mirabolicCompactInduced_ne_bot v, ?_, mirabolicCompactInduced_le_of_smooth_ne_bot v⟩
  intro M hM hne
  exact le_antisymm hM (mirabolicCompactInduced_le_of_smooth_ne_bot v M
    (isSmooth_of_compactCoind_containment v M hM) hne)


/-- The compact mirabolic model is irreducible in Mathlib's representation
interface, in addition to its explicit socle characterization. -/
theorem mirabolicCompactInduced_isIrreducible :
    Representation.IsIrreducible (k := ℂ) (G := mirabolicSubgroup (n + 1) Fv)
      (V := (mirabolicCompactInduced v n).toSubmodule)
      (mirabolicCompactInduced v n).toRepresentation := by
  let C := mirabolicCompactInduced v n
  change IsSimpleOrder (Subrepresentation C.toRepresentation)
  have hc : C.toSubmodule ≠ ⊥ := fun h =>
    mirabolicCompactInduced_ne_bot v (Subrepresentation.toSubmodule_injective h)
  have hbt : (⊥ : Subrepresentation C.toRepresentation) ≠ ⊤ := by
    intro h
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    let y : C.toSubmodule := ⟨x, hx⟩
    have hy : y ∈ (⊥ : Subrepresentation C.toRepresentation) := by
      rw [h]
      trivial
    change y ∈ (⊥ : Submodule ℂ C.toSubmodule) at hy
    exact hx0 (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 hy))
  let _ : Nontrivial (Subrepresentation C.toRepresentation) := ⟨⟨⊥, ⊤, hbt⟩⟩
  refine ⟨?_⟩
  intro M
  by_cases hm : M = ⊥
  · exact Or.inl hm
  let S : Subrepresentation (mirabolicWhittakerCoind v n) :=
    { toSubmodule := M.toSubmodule.map C.toSubmodule.subtype
      apply_mem_toSubmodule := fun g x hx => by
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨C.toRepresentation g y, M.apply_mem_toSubmodule g hy, rfl⟩ }
  have hs : S ≤ C := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.prop
  have hs0 : S ≠ ⊥ := by
    intro h
    apply hm
    refine le_antisymm ?_ bot_le
    intro y hy
    have hy' : y.val ∈ S := ⟨y, hy, rfl⟩
    rw [h] at hy'
    change y.val ∈ (⊥ : Submodule ℂ (MirabolicWhittakerCoindSpace v n)) at hy'
    change y ∈ (⊥ : Submodule ℂ C.toSubmodule)
    exact (Submodule.mem_bot ℂ).2 (Subtype.ext ((Submodule.mem_bot ℂ).1 hy'))
  have he : S = C := (mirabolicCompactInduced_essential_socle v).2.1 S hs hs0
  refine Or.inr (le_antisymm le_top (fun y _ => ?_))
  have hy : y.val ∈ S := by rw [he]; exact y.prop
  obtain ⟨z, hz, hzy⟩ := hy
  exact (show z = y from Subtype.ext hzy) ▸ hz

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
