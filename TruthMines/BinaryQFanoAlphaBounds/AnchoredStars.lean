import TruthMines.BinaryQFanoAlphaBounds.SymplecticPolarityBound

/-!
# Reduction to marked stars

Choose at least twelve focal points. Their supporting linear forms are symmetric on
this set, hence induce an alternating form on its span. Choose a pair where
the pairing is one. Keeping the two supporting hyperplanes fixed leaves
only a four-dimensional change of coordinates.

`StarBounds` is the finite assertion checked independently in
`experiments/binary-q-fano-extremal-sections/verify_sections.py`. All results
using the external check take this proposition as an explicit hypothesis.
-/

namespace TruthMines.BinaryQFanoAlphaBounds

open Classical

namespace AnchoredStars

abbrev Coord := ZMod 2 × ZMod 2 × (Fin 4 → ZMod 2)

def left : Coord := (1, 0, 0)
def right : Coord := (0, 1, 0)

variable {H : Type*} [AddCommGroup H] [Module (ZMod 2) H] [Fintype H]

/-- Put the given pair and both forms into standard position simultaneously. -/
theorem coordinates (hd : Module.finrank (ZMod 2) H = 6)
    (p q : H) (a b : H →ₗ[ZMod 2] ZMod 2)
    (hap : a p = 0) (haq : a q = 1) (hbp : b p = 1) (hbq : b q = 0) :
    ∃ e : Coord ≃ₗ[ZMod 2] H, e left = p ∧ e right = q ∧
      (∀ x, a (e x) = x.2.1) ∧ (∀ x, b (e x) = x.1) := by
  let L := b.prod a
  have hsurj : Function.Surjective L := by
    rintro ⟨x, y⟩
    refine ⟨x • p + y • q, ?_⟩
    simp [L, hap, haq, hbp, hbq]
  have hdim : Module.finrank (ZMod 2) (LinearMap.ker L) = 4 := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
      Module.finrank_self, hd] at h
    omega
  let j := (Module.finBasisOfFinrankEq (ZMod 2) (LinearMap.ker L) hdim).equivFun.symm
  let E : Coord →ₗ[ZMod 2] H :=
    { toFun := fun x => x.1 • p + x.2.1 • q + (j x.2.2 : H)
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add, Submodule.coe_add]
        abel
      map_smul' := by
        intro r x
        simp [smul_add, smul_smul] }
  have hpair (x : Coord) : L (E x) = (x.1, x.2.1) := by
    have hj := LinearMap.mem_ker.mp (j x.2.2).property
    change L (x.1 • p + x.2.1 • q + (j x.2.2 : H)) = _
    rw [map_add, hj, add_zero]
    simp [L, hap, haq, hbp, hbq]
  have hinj : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x,y,z⟩ h
    have he := hpair (x,y,z)
    rw [h, map_zero] at he
    have hx : x = 0 := congrArg Prod.fst he.symm
    have hy : y = 0 := congrArg Prod.snd he.symm
    subst x y
    have hz : j z = 0 := Subtype.ext (by simpa [E] using h)
    rw [(LinearEquiv.map_eq_zero_iff j).mp hz]
    rfl
  have hdim' : Module.finrank (ZMod 2) Coord = Module.finrank (ZMod 2) H := by
    simp [Coord, Module.finrank_prod, hd]
  let e := LinearEquiv.ofBijective E
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mp hinj⟩
  refine ⟨e, ?_, ?_, fun x => congrArg Prod.snd (hpair x), fun x => congrArg Prod.fst (hpair x)⟩
  · change E left = p
    simp [E, left]
  · change E right = q
    simp [E, right]

variable [DecidableEq H]

/-- The five planes at `x` fit in the kernel of the nonzero row `f`. -/
def Star (K : HyperplaneSection Coord) (x : Coord) (f : Coord →ₗ[ZMod 2] ZMod 2) : Prop :=
  x ≠ 0 ∧ f ≠ 0 ∧ ∀ B ∈ K.blocks, x ∈ B → B ≤ LinearMap.ker f

/-- Finite certificate interface. The rows are only prescribed on the
span of the marked points, except for the two specified rows. Each
other row may be extended to the full space independently. -/
def StarBounds : Prop :=
  ∀ (K : HyperplaneSection Coord) (A : Finset Coord)
    (f : Coord → (Coord →ₗ[ZMod 2] ZMod 2)),
    12 ≤ A.card → left ∈ A → right ∈ A →
    (∀ x, f left x = x.2.1) → (∀ x, f right x = x.1) →
    Set.InjOn f (A : Set Coord) →
    (∀ x ∈ A, Star K x (f x)) →
    (let F := Submodule.span (ZMod 2) (A : Set Coord)
     ∃ ω : AltForm F, ∀ x (hx : x ∈ A) (y : F),
       ω.toFun ⟨x, Submodule.subset_span hx⟩ y = f x y) →
    A.card ≤ 15 ∧ Submodule.span (ZMod 2) (A : Set Coord) ≠ ⊤

private theorem span_form (A : Finset Coord) (f : Coord → (Coord →ₗ[ZMod 2] ZMod 2))
    (hdiag : ∀ x ∈ A, f x x = 0)
    (hsym : ∀ x ∈ A, ∀ y ∈ A, f x y = f y x) :
    let F := Submodule.span (ZMod 2) (A : Set Coord)
    ∃ ω : AltForm F, ∀ x (hx : x ∈ A) (y : F),
      ω.toFun ⟨x, Submodule.subset_span hx⟩ y = f x y := by
  let F := Submodule.span (ZMod 2) (A : Set Coord)
  let S : Set F := {x | (x : Coord) ∈ A}
  have hspan : Submodule.span (ZMod 2) S = ⊤ := by
    apply Submodule.map_injective_of_injective F.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have he : F.subtype '' S = (A : Set Coord) := by
      ext x
      exact ⟨fun ⟨_, hx, e⟩ => e ▸ hx, fun hx => ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
    rw [he]
  obtain ⟨ω, hω⟩ := exists_altForm_of_spanning_symmetric_forms S hspan
    (fun x _ => (f x).comp F.subtype) (fun x hx => hdiag x hx)
    (fun x hx y hy => hsym x hx y hy)
  exact ⟨ω, fun x hx y => LinearMap.congr_fun (hω ⟨x, Submodule.subset_span hx⟩ hx) y⟩

private noncomputable def transport (K : HyperplaneSection H) (e : Coord ≃ₗ[ZMod 2] H) :
    HyperplaneSection Coord where
  dim_eq_six := e.finrank_eq.trans K.dim_eq_six
  blocks := K.blocks.image (Submodule.map e.symm.toLinearMap)
  block_finrank := by
    intro B hB
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    exact (e.symm.finrank_map_eq b).trans (K.block_finrank b hb)
  line_at_most_one_block := by
    intro B hB C hC hne
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hC
    rw [← Submodule.map_inf _ e.symm.injective, e.symm.finrank_map_eq]
    exact K.line_at_most_one_block b hb c hc (fun h => hne (congrArg _ h))
  five_blocks_through_point := by
    intro x hx
    rw [Finset.filter_image, Finset.card_image_of_injective _
      (Submodule.map_injective_of_injective e.symm.injective)]
    rw [← K.five_blocks_through_point (e x) (fun h => hx ((e.map_eq_zero_iff).mp h))]
    congr 1
    apply Finset.filter_congr
    intro B _
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · exact fun h => ⟨e x, h, e.symm_apply_apply x⟩

private noncomputable def row (K : HyperplaneSection H) (x : H) : H →ₗ[ZMod 2] ZMod 2 :=
  if hx : x ∈ focalPoints K then
    linearFormOfHyperplane (F := betaFlatOfFocus K hx)
      (by rw [(betaFlatOfFocus_spec K hx).1, K.dim_eq_six])
  else 0

private lemma row_ker (K : HyperplaneSection H) {x : H} (hx : x ∈ focalPoints K) :
    LinearMap.ker (row K x) = betaFlatOfFocus K hx := by
  rw [row, dite_eq_left hx, linearFormOfHyperplane_ker]

private lemma row_symm (K : HyperplaneSection H) {x y : H}
    (hx : x ∈ focalPoints K) (hy : y ∈ focalPoints K) : row K x y = row K y x := by
  rw [zmod2_eq_iff_zero_iff, ← LinearMap.mem_ker, ← LinearMap.mem_ker, row_ker K hx, row_ker K hy,
    mem_betaFlatOfFocus_iff K hx (betaFlatOfFocus_spec K hy).2.1,
    mem_betaFlatOfFocus_iff K hy (betaFlatOfFocus_spec K hx).2.1]
  constructor
  · rintro (heq | ⟨B, hBk, hxB, hyB⟩)
    · exact Or.inl heq.symm
    · exact Or.inr ⟨B, hBk, hyB, hxB⟩
  · rintro (heq | ⟨B, hBk, hyB, hxB⟩)
    · exact Or.inl heq.symm
    · exact Or.inr ⟨B, hBk, hxB, hyB⟩

private lemma row_inj (K : HyperplaneSection H) {x y : H}
    (hx : x ∈ focalPoints K) (hy : y ∈ focalPoints K) (he : row K x = row K y) : x = y := by
  have hh := congrArg LinearMap.ker he
  rw [row_ker K hx, row_ker K hy] at hh
  have h := betaFlatOfFocus_spec K hx
  rw [hh] at h
  exact betaFlat_focus_unique K h (betaFlatOfFocus_spec K hy)

/-- If every pair were orthogonal, all the supporting hyperplanes
would contain a common subspace of dimension at least four. -/
private theorem exists_pair (K : HyperplaneSection H) (S : Finset H)
    (hS : S ⊆ focalPoints K) (h12 : 12 ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, row K p q = 1 := by
  by_contra! h
  let F := Submodule.span (ZMod 2) (S : Set H)
  have hle : S ⊆ (Finset.univ.erase (0 : H)).filter (· ∈ F) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hS hx)).1, Submodule.subset_span hx⟩
  have hd : 4 ≤ Module.finrank (ZMod 2) F := by
    have hc := (Finset.card_le_card hle).trans (card_submodule_nonzero F).le
    by_contra! hlt
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show Module.finrank (ZMod 2) F ≤ 3 by omega)
    omega
  have hbound := card_hyperplanes_containing_le (n := 5) K.dim_eq_six F
  have hm : S.card ≤ 2 ^ (6 - Module.finrank (ZMod 2) F) - 1 := by
    rw [K.dim_eq_six] at hbound
    refine le_trans (Finset.card_le_card_of_injOn (fun x => LinearMap.ker (row K x)) ?_ ?_) hbound
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · change Module.finrank (ZMod 2) (LinearMap.ker (row K x)) = 5
        rw [row_ker K (hS hx)]
        exact (betaFlatOfFocus_spec K (hS hx)).1
      · apply Submodule.span_le.mpr
        intro y hy
        exact LinearMap.mem_ker.mpr ((zmod2_smul_cases _).resolve_right (h x hx y hy))
    · intro x hx y hy he
      have hh := betaFlatOfFocus_spec K (hS hx)
      change LinearMap.ker (row K x) = LinearMap.ker (row K y) at he
      rw [row_ker K (hS hx), row_ker K (hS hy)] at he
      rw [he] at hh
      exact betaFlat_focus_unique K hh (betaFlatOfFocus_spec K (hS hy))
  have := Nat.pow_le_pow_right (n := 2) (by decide)
    (show 6 - Module.finrank (ZMod 2) F ≤ 2 by omega)
  omega

private lemma row_star (K : HyperplaneSection H) (e : Coord ≃ₗ[ZMod 2] H)
    {x : Coord} (hx : e x ∈ focalPoints K) :
    Star (transport K e) x ((row K (e x)).comp e.toLinearMap) := by
  have hβ := betaFlatOfFocus_spec K hx
  refine ⟨fun h => hβ.2.1 (by rw [h, map_zero]), ?_, ?_⟩
  · intro h
    have hz : row K (e x) = 0 := by
      ext y
      obtain ⟨z, rfl⟩ := e.surjective y
      exact LinearMap.congr_fun h z
    have hd := hβ.1
    rw [← row_ker K hx, hz, LinearMap.ker_zero, finrank_top, K.dim_eq_six] at hd
    contradiction
  · intro B hB hxB
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    have hxb : e x ∈ b := by
      obtain ⟨y, hy, he⟩ := hxB
      rw [← he]
      simpa using hy
    rintro z ⟨y, hy, rfl⟩
    change e (e.symm y) ∈ LinearMap.ker (row K (e x))
    rw [e.apply_symm_apply, row_ker K hx]
    exact block_le_betaFlat_of_mem_focus K hβ hb hxb hy

/-- The bounds apply to every marked subset, including all the focal points. -/
theorem marked_bound (cert : StarBounds) (K : HyperplaneSection H) (S : Finset H)
    (hS : S ⊆ focalPoints K) (h12 : 12 ≤ S.card) :
    S.card ≤ 15 ∧ Submodule.span (ZMod 2) (S : Set H) ≠ ⊤ := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_pair K S hS h12
  have hdiag : ∀ x ∈ focalPoints K, row K x x = 0 := by
    intro x hx
    rw [← LinearMap.mem_ker, row_ker K hx]
    exact (betaFlatOfFocus_spec K hx).2.2.1
  obtain ⟨e, heP, heQ, ha, hb⟩ := coordinates K.dim_eq_six p q (row K p) (row K q)
    (hdiag p (hS hp)) hpq ((row_symm K (hS hq) (hS hp)).trans hpq) (hdiag q (hS hq))
  let A := S.image e.symm
  let f := fun x => (row K (e x)).comp e.toLinearMap
  have hA : ∀ x, x ∈ A ↔ e x ∈ S := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simpa using hy
    · exact fun hx => Finset.mem_image.mpr ⟨e x, hx, e.symm_apply_apply x⟩
  have hmem : ∀ x ∈ A, e x ∈ focalPoints K := fun x hx => hS ((hA x).mp hx)
  have hcard : A.card = S.card := Finset.card_image_of_injective S e.symm.injective
  have hinj : Set.InjOn f (A : Set Coord) := by
    intro x hx y hy he
    apply e.injective
    apply row_inj K (hmem x hx) (hmem y hy)
    ext z
    obtain ⟨w, rfl⟩ := e.surjective z
    exact LinearMap.congr_fun he w
  have hrigid := cert (transport K e) A f (by omega)
    ((hA left).mpr (by rwa [heP])) ((hA right).mpr (by rwa [heQ]))
    (fun x => by change row K (e left) (e x) = _; rw [heP, ha])
    (fun x => by change row K (e right) (e x) = _; rw [heQ, hb])
    hinj (fun x hx => row_star K e (hmem x hx))
    (span_form A f (fun x hx => hdiag _ (hmem x hx))
      (fun x hx y hy => row_symm K (hmem x hx) (hmem y hy)))
  refine ⟨by omega, fun htop => hrigid.2 ?_⟩
  change Submodule.span (ZMod 2) (↑(S.image e.symm) : Set Coord) = ⊤
  rw [Finset.coe_image]
  change Submodule.span (ZMod 2) (e.symm.toLinearMap '' (S : Set H)) = ⊤
  rw [← Submodule.map_span, htop, Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective]

theorem focal_bound (cert : StarBounds) (K : HyperplaneSection H) :
    (focalPoints K).card ≤ 15 := by
  by_cases h : 12 ≤ (focalPoints K).card
  · exact (marked_bound cert K _ (Finset.Subset.refl _) h).1
  · omega

theorem spanning_bound (cert : StarBounds) (K : HyperplaneSection H)
    (hspan : Submodule.span (ZMod 2) (focalPoints K : Set H) = ⊤) :
    (focalPoints K).card ≤ 11 := by
  by_contra! h
  exact (marked_bound cert K _ (Finset.Subset.refl _) h).2 hspan

/-- The upper bound and the kernel-checked example attaining it. -/
theorem sharp_section_bound (cert : StarBounds) (K : HyperplaneSection H) :
    (betaFlats K).card ≤ 15 ∧ 48 ≤ (nonFocalPoints K).card ∧
    (betaFlats fortyEightHyperplaneSection).card = 15 := by
  have hf := focal_bound cert K
  rw [card_betaFlats_eq_card_focalPoints]
  have hsum := card_nonFocalPoints_add_card_focalPoints K
  exact ⟨hf, by omega, fortyEightHyperplaneSection_betaFlats_and_nonFocalPoints.1⟩

end AnchoredStars

end TruthMines.BinaryQFanoAlphaBounds
