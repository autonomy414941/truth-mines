module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicColumnLocalization

/-!
# Joint detection by the ordinary and nonzero-row column quotients

A finite cover of a compact dual lattice turns local relation witnesses
into averages over one common compact subgroup.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Matrix NumberField Representation Set Filter
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "Fv" => Place.Completion (Place.fin v)
local notation "P" => mirabolicSubgroup (n + 2) Fv
local notation "U" => Multiplicative (Fin (n + 1) → Fv)

/-- The ordinary quotient and all translated theta quotients detect every
vector of a smooth representation of the actual mirabolic. -/
theorem mirabolicJointColumnLocalizations_detect
    (ρ : Representation ℂ P V) (hρ : IsSmooth ρ) (x : V)
    (h0 : Coinvariants.mk (ρ.comp (mirabolicColumn (n + 1) Fv)) x = 0)
    (hθ : ∀ p : P, Coinvariants.mk (mirabolicColumnThetaTwist v ρ) (ρ p x) = 0) :
    x = 0 := by
  classical
  let col := mirabolicColumn (n + 1) Fv
  let σ : Representation ℂ U V := ρ.comp col
  have hσ : IsSmooth σ := fun z => (hρ z).preimage continuous_mirabolicColumn
  obtain ⟨c0, hc0, hsmall⟩ := exists_mirabolicScaledColumnLattice_subset_nhds v
    ((hσ x).mem_nhds (σ.stabilizer x).one_mem)
  let L0 := mirabolicScaledColumnLattice v (n + 1) c0
  let B := mirabolicColumnAnnihilator v L0
  have hFix : ∀ b ∈ L0, σ b x = x := fun _ hb => hsmall hb
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp
    (isCompact_mirabolicColumnAnnihilator_lattice v c0 hc0)
  let τ (r : B) := SmoothAveraging.inverseCharacterTwist
    (mirabolicColumnPairing v (n + 1) r.val) σ
  have hwitness (r : B) : ∃ (T : Finset V) (g : T → U) (w : T → V),
      x ∈ Submodule.span ℂ (T : Set V) ∧
        ∀ t : T, t.val = τ r (g t) (w t) - w t := by
    have hr : Coinvariants.mk (τ r) x = 0 :=
      mirabolicRowLocalization_vanishes_of_ordinary_theta v ρ x h0 hθ r.val.toAdd
    obtain ⟨T, hT, hspan⟩ :=
      Submodule.mem_span_finite_of_mem_span ((Coinvariants.mk_eq_zero (τ r)).1 hr)
    have hW (t : T) : ∃ (u : U) (w : V), t.val = τ r u w - w := by
      obtain ⟨⟨u, w⟩, h⟩ := hT t.prop
      exact ⟨u, w, h.symm⟩
    choose g w hw using hW
    exact ⟨T, g, w, hspan, hw⟩
  choose T g w hSpan hRel using hwitness
  let W (r : B) : Set B := {y | ∀ t : T r,
    (mirabolicColumnPairing v (n + 1) y.val (g r t)).val =
      (mirabolicColumnPairing v (n + 1) r.val (g r t)).val}
  have hF (b : U) :
      IsLocallyConstant (fun r : B => (mirabolicColumnPairing v (n + 1) r.val b).val) := by
    apply (Place.locallyConstant_psi_fin v).comp_continuous
    have hr : Continuous (fun r : B => (r.val.toAdd : Fin (n + 1) → Fv)) := continuous_subtype_val
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hr).mul continuous_const
  have hOpen (r : B) : IsOpen (W r) := by
    have he : W r = ⋂ t : T r, {y : B |
        (mirabolicColumnPairing v (n + 1) y.val (g r t)).val =
          (mirabolicColumnPairing v (n + 1) r.val (g r t)).val} := by
      ext y
      simp only [W, mem_ofPred_eq, mem_iInter]
    rw [he]
    exact isOpen_iInter_of_finite fun t => ((hF (g r t)).isClopen_fiber _).2
  have hCover : (Set.univ : Set B) ⊆ ⋃ r : B, W r :=
    fun r _ => mem_iUnion_of_mem r fun _ => rfl
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover W hOpen hCover
  let I := Σ r : ↥S, ↥(T r.val)
  let colW (i : I) : U := g i.1.val i.2
  let vecW (i : I) : V := w i.1.val i.2
  obtain ⟨c, hc, hbig⟩ :=
    exists_mirabolicScaledColumnLattice_contains_finset v (Finset.univ.image colW)
  let L := mirabolicScaledColumnLattice v (n + 1) c
  have hg (i : I) : colW i ∈ L :=
    hbig _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp
    (isCompact_mirabolicScaledColumnLattice v c)
  let σL := σ.comp L.subtype
  have hσL : IsSmooth σL := fun z => (hσ z).preimage continuous_subtype_val
  obtain ⟨H, _, hFixW⟩ := CompactAveraging.exists_openNormal_fixing
    σL σL hσL hσL (fun _ : Unit => x) vecW
  let J : Subgroup L := H.toSubgroup ⊓ L0.comap L.subtype
  have hJ : ∀ j : J, j.val.val ∈ L0 := fun j => j.prop.2
  have hJopen : IsOpen (J : Set L) := H.toOpenSubgroup.isOpen.inter
    ((isOpen_mirabolicScaledColumnLattice v c0 hc0).preimage continuous_subtype_val)
  let _ : Finite (L ⧸ J) := J.quotient_finite_of_isOpen hJopen
  let _ : Fintype (L ⧸ J) := Fintype.ofFinite _
  obtain ⟨s, hs⟩ := (QuotientGroup.mk'_surjective J).hasRightInverse
  apply mirabolicColumnAverages_detect v hc0 hc J s hs hJ σ x hFix
  intro r
  obtain ⟨u, hu⟩ := mem_iUnion.mp (hS (mem_univ r))
  obtain ⟨huS, hru⟩ := mem_iUnion.mp hu
  let avg := CompactAveraging.averageAlong (τ r) (L.subtype ∘ s)
  have hKer : Submodule.span ℂ (T u : Set V) ≤ LinearMap.ker avg := by
    apply Submodule.span_le.mpr
    intro z hz
    let t : T u := ⟨z, hz⟩
    let i : I := ⟨⟨u, huS⟩, t⟩
    have he : mirabolicColumnPairing v (n + 1) r.val (g u t) =
        mirabolicColumnPairing v (n + 1) u.val (g u t) :=
      Units.ext (hru t)
    have hh : z = τ r (g u t) (w u t) - w u t := by
      have h := hRel u t
      change z = τ u (g u t) (w u t) - w u t at h
      simpa only [τ, SmoothAveraging.inverseCharacterTwist_apply, ← he] using h
    have hJfix : J ≤ Representation.stabilizer ((τ r).comp L.subtype) (w u t) := by
      intro j hj
      have hchar : mirabolicColumnPairing v (n + 1) r.val j.val = 1 :=
        r.prop ⟨j.val, hj.2⟩
      have hact : σ j.val (w u t) = w u t := hFixW i hj.1
      change τ r j.val (w u t) = w u t
      simp only [τ, SmoothAveraging.inverseCharacterTwist_apply, hchar, inv_one,
        Units.val_one, one_smul, hact]
    change avg z = 0
    rw [hh, map_sub]
    exact sub_eq_zero.mpr (CompactAveraging.averageAlong_quotient_action
      (τ r) L J s hs ⟨colW i, hg i⟩ (w u t) hJfix)
  exact hKer (hSpan u)

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
