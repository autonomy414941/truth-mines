module

public import TruthMines.Core.Combinatorics.SimplicialComplex

/-!
# Block expansion of finite simplicial complexes

The full-block map sends a set of copies to the original vertices for which
every copy is present. Requiring an omission in each prescribed block gives
a constructible family; pulling back a constructible complex through the
full-block map preserves constructibility with the corresponding rank shift.
Choosing a single designated copy in every equal-sized block also identifies
a principal filter with the original Boolean lattice.

This is the established block-expansion construction formerly used directly
by the Stanley ideal, Herzog comparison and Stanley powers proofs.
-/

@[expose] public section

namespace TruthMines.Core.Combinatorics.BlockExpansion

open Finset

section Omissions

variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {p : W → V} {U R : Finset W} {D : Finset V} {z : W}

/-- Subsets of `U` omitting at least one representative in `R` of each color in `D`. -/
def avoid (p : W → V) (U R : Finset W) (D : Finset V) : Set (Finset W) :=
  {u | u ⊆ U ∧ ∀ v ∈ D, ∃ t ∈ R, p t = v ∧ t ∉ u}

private theorem first_part (hz : z ∈ R) {u : Finset W} (hu : u ⊆ U) (hn : z ∉ u) :
    u ∈ avoid p U R D ↔ u ∈ avoid p (U.erase z) (R.erase z) (D.erase (p z)) := by
  constructor
  · intro h
    refine ⟨subset_erase.mpr ⟨hu, hn⟩, ?_⟩
    intro v hv
    obtain ⟨hne, hv⟩ := mem_erase.mp hv
    obtain ⟨t, ht, he, hm⟩ := h.2 v hv
    exact ⟨t, mem_erase.mpr ⟨fun h => hne (he.symm.trans (congrArg p h)), ht⟩, he, hm⟩
  intro h
  refine ⟨hu, ?_⟩
  intro v hv
  by_cases he : v = p z
  · exact ⟨z, hz, he.symm, hn⟩
  obtain ⟨t, ht, ht'⟩ := h.2 v (mem_erase.mpr ⟨he, hv⟩)
  exact ⟨t, (mem_erase.mp ht).2, ht'⟩

private theorem split_avoid (hz : z ∈ R) (D : Finset V) :
    avoid p U R D =
      avoid p (U.erase z) (R.erase z) (D.erase (p z)) ∪ avoid p U (R.erase z) D := by
  ext u
  constructor
  · intro h
    by_cases hn : z ∈ u
    · right
      refine ⟨h.1, ?_⟩
      intro v hv
      obtain ⟨t, ht, he, hm⟩ := h.2 v hv
      exact ⟨t, mem_erase.mpr ⟨fun e => hm (e.symm ▸ hn), ht⟩, he, hm⟩
    exact .inl ((first_part hz h.1 hn).mp h)
  rintro (h | h)
  · have hs := subset_erase.mp h.1
    exact (first_part hz hs.1 hs.2).mpr h
  refine ⟨h.1, ?_⟩
  intro v hv
  obtain ⟨t, ht, ht'⟩ := h.2 v hv
  exact ⟨t, (mem_erase.mp ht).2, ht'⟩

private theorem both_parts (p : W → V) (U R : Finset W) (D : Finset V) (z : W) :
    avoid p (U.erase z) (R.erase z) (D.erase (p z)) ∩ avoid p U (R.erase z) D =
      avoid p (U.erase z) (R.erase z) D := by
  ext u
  exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h =>
    ⟨⟨h.1, fun v hv => h.2 v (mem_erase.mp hv).2⟩, ⟨h.1.trans (erase_subset _ _), h.2⟩⟩⟩

/-- If every prescribed color has a representative, the avoidance family is
constructible with rank equal to the size of `U` minus the number of colors. -/
theorem avoid_constructible (hru : R ⊆ U) (hd : D ⊆ R.image p) :
    Constructible (U.card - D.card) (avoid p U R D) := by
  induction R using Finset.strongInductionOn generalizing D U with
  | _ R ih =>
    rcases D.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simpa [avoid] using Constructible.simplex U
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (hd hv)
    have hzu := hru hz
    have hr : R.erase z ⊂ R := erase_ssubset hz
    have hs : R.erase z ⊆ U.erase z := erase_subset_erase _ hru
    have hd' : D.erase (p z) ⊆ (R.erase z).image p := by
      intro j hj
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      obtain ⟨t, ht, rfl⟩ := mem_image.mp (hd hj)
      exact mem_image.mpr ⟨t, mem_erase.mpr ⟨fun he => hne (congrArg p he), ht⟩, rfl⟩
    have h₁ := ih _ hr hs hd'
    have hcard : (U.erase z).card - (D.erase (p z)).card = U.card - D.card := by
      have := card_erase_add_one hzu
      have := card_erase_add_one hv
      omega
    rw [hcard] at h₁
    rw [split_avoid hz D]
    by_cases he : D ⊆ (R.erase z).image p
    · have h₂ := ih _ hr (hs.trans (erase_subset _ _)) he
      have h₃ := ih _ hr hs he
      have hle := (card_le_card he).trans (card_image_le.trans (card_le_card hs))
      have hstep : U.card - D.card = (U.erase z).card - D.card + 1 := by
        have := card_erase_add_one hzu
        omega
      rw [hstep] at h₁ h₂ ⊢
      apply Constructible.glue h₁ h₂
      rwa [both_parts]
    have hn : avoid p U (R.erase z) D = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro u hu
      apply he
      intro v hv
      obtain ⟨t, ht, ht', _⟩ := hu.2 v hv
      exact mem_image.mpr ⟨t, ht, ht'⟩
    rwa [hn, Set.union_empty]

end Omissions

section Expansion

variable {V W : Type} [Fintype V] [Fintype W]

open scoped Classical in
/-- The vertices whose entire fiber under `p` is contained in the set of copies. -/
noncomputable def full (p : W → V) (t : Finset W) : Finset V :=
  univ.filter fun v => ∀ z, p z = v → z ∈ t

@[simp] theorem mem_full {p : W → V} {t : Finset W} {v : V} :
    v ∈ full p t ↔ ∀ z, p z = v → z ∈ t := by
  classical
  simp [full]

/-- The inverse image of a face family under the full-block map. -/
def expanded (p : W → V) (K : Set (Finset V)) := {t | full p t ∈ K}

private theorem simplex_expanded [DecidableEq V] (p : W → V) (s : Finset V) :
    expanded p {t | t ⊆ s} = avoid p univ univ (univ \ s) := by
  ext t
  change full p t ⊆ s ↔ t ⊆ univ ∧ _
  constructor
  · intro hs
    refine ⟨subset_univ _, ?_⟩
    intro v hv
    by_contra hn
    apply (mem_sdiff.mp hv).2
    exact hs (mem_full.mpr (fun z hz => by_contra fun ht => hn ⟨z, mem_univ _, hz, ht⟩))
  rintro ⟨_, h⟩ v hv
  by_contra hn
  obtain ⟨z, _, hz, ht⟩ := h v (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
  exact ht (mem_full.mp hv z hz)

/-- Block expansion along a surjection preserves constructibility, shifting rank
by the exact number of additional vertices. -/
theorem expanded_constructible {K : Set (Finset V)} {r : ℕ} (h : Constructible r K)
    {p : W → V} (hp : Function.Surjective p) :
    Constructible (Fintype.card W - Fintype.card V + r) (expanded p K) := by
  classical
  induction h with
  | simplex s =>
    have he : univ \ s ⊆ (univ : Finset W).image p := by
      intro v _
      obtain ⟨z, rfl⟩ := hp v
      exact mem_image_of_mem _ (mem_univ _)
    have h₁ := avoid_constructible (Finset.Subset.refl _) he
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_univ] at h₁
    have hl := Fintype.card_le_of_surjective p hp
    have hs := card_le_univ s
    rw [simplex_expanded, show Fintype.card W - Fintype.card V + s.card =
      Fintype.card W - (Fintype.card V - s.card) by omega]
    exact h₁
  | glue _ _ _ h₁ h₂ h₃ =>
    exact Constructible.glue h₁ h₂ h₃

end Expansion

section PrincipalFilter

variable {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
  {a : V → U} {s t : Finset V} {x : Finset (V × U)}

/-- Lift a set of vertices by including every copy except the designated copies
of vertices outside the set. -/
def liftSet (a : V → U) (s : Finset V) : Finset (V × U) :=
  univ.filter fun z => z.2 ≠ a z.1 ∨ z.1 ∈ s

/-- The least set of copies containing every nondesignated copy. -/
def cut (a : V → U) := liftSet a ∅

@[simp] theorem mem_lift {v : V} {b : U} :
    (v, b) ∈ liftSet a s ↔ b ≠ a v ∨ v ∈ s := by simp [liftSet]

@[simp] theorem mem_cut {v : V} {b : U} :
    (v, b) ∈ cut a ↔ b ≠ a v := by simp [cut]

/-- Taking full blocks recovers the original set of vertices. -/
@[simp] theorem full_lift (a : V → U) (s : Finset V) :
    full Prod.fst (liftSet a s) = s := by
  ext v
  rw [mem_full]
  constructor
  · intro h
    simpa using h (v, a v) rfl
  intro hv
  rintro ⟨j, b⟩ rfl
  exact mem_lift.mpr (.inr hv)

theorem cut_subset (a : V → U) (s : Finset V) : cut a ⊆ liftSet a s := by
  rintro ⟨v, b⟩ h
  exact mem_lift.mpr (.inl (mem_cut.mp h))

/-- The lift preserves and reflects containment. -/
theorem lift_subset : liftSet a s ⊆ liftSet a t ↔ s ⊆ t := by
  constructor
  · intro h v hv
    have := h (show (v, a v) ∈ liftSet a s from mem_lift.mpr (.inr hv))
    simpa using this
  rintro h ⟨v, b⟩ hb
  exact mem_lift.mpr ((mem_lift.mp hb).imp_right (@h v))

/-- Above the cut, the lift and full-block maps are inverse. -/
theorem lift_full (h : cut a ⊆ x) : liftSet a (full Prod.fst x) = x := by
  ext ⟨v, b⟩
  rw [mem_lift, mem_full]
  constructor
  · exact fun he => he.elim (fun hn => h (mem_cut.mpr hn)) (fun hx => hx _ rfl)
  intro hx
  by_cases hb : b = a v
  · right
    rintro ⟨j, c⟩ rfl
    by_cases he : c = b
    · rwa [he]
    exact h (mem_cut.mpr (fun he' => he (he'.trans hb.symm)))
  exact .inl hb

/-- Lifting shifts set cardinality by the number of nondesignated copies. -/
theorem card_lift (a : V → U) (s : Finset V) :
    (liftSet a s).card = Fintype.card (V × U) - Fintype.card V + s.card := by
  have he : (liftSet a s)ᶜ = sᶜ.image (fun i => (i, a i)) := by
    ext ⟨v,b⟩
    simp [eq_comm, and_comm]
  have hc := congrArg Finset.card he
  rw [card_compl, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_compl] at hc
  have hv := Fintype.card_le_of_injective (fun i => (i, a i)) (fun _ _ h => (Prod.mk.inj h).1)
  have := card_le_univ (liftSet a s)
  have := card_le_univ s
  omega

end PrincipalFilter

end TruthMines.Core.Combinatorics.BlockExpansion
