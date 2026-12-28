module

public import TruthMines.Results.ZetaMultiplicity.CharacterMass
public import TruthMines.Results.ZetaMultiplicity.Certified
import TruthMines.Results.ZetaMultiplicity.InvolutionOrders
import Mathlib.Tactic.FieldSimp

/-!
# Multiplicity amplification by orbits of linear characters

Assume a positive sum of linear-character orders is bounded by the
order in the top field. For a character with sufficiently many
distinct twists of the same order, a single nonzero coefficient then
forces a large multiplicity.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open Finset
open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {G H X M : Type} [Group G] [Group H] [Group X] [Field M] [NumberField M]
    {ρ : G →* Gal(M/ℚ)} {v : G → qbar} {s : ℂ}

theorem Positive.comp {v : G → qbar} (hv : Positive v)
    (i : H →* G) (hi : Function.Injective i) : Positive (v ∘ i) :=
  fun j hj => hv (i.comp j) (hi.comp hj)

theorem Local.comp (hv : Local ρ s v) {j : H →* G} (hj : Function.Injective j) :
    Local (ρ.comp j) s (v ∘ j) := by
  refine ⟨?_, Positive.comp hv.positive j hj, ?_⟩
  · intro x y he
    obtain ⟨g, rfl⟩ := isConj_iff.mp he
    apply hv.invariant
    exact isConj_iff.mpr ⟨j g, by rw [map_mul, map_mul, map_inv]⟩
  intro A _ _ i hi
  have he := hv.fixed (j.comp i) (hj.comp hi)
  rw [MonoidHom.range_comp, subfield, Subgroup.map_map] at he
  exact he

theorem Local.one (hv : Local ρ s v) : v 1 = (multiplicity M s : qbar) := by
  have he := hv.fixed (⊥ : Subgroup G).subtype (⊥ : Subgroup G).subtype_injective
  rw [Subgroup.subtype_range, subfield_bot_multiplicity] at he
  have hh : ((default : (⊥ : Subgroup G)) : G) = 1 := (default : (⊥ : Subgroup G)).property
  simpa [coeff, hh] using he

omit [Group X] in
theorem orbit_bound {A : Type} [Fintype A] {S T : Finset X} (hst : S ⊆ T)
    (w : X → ℤ) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x ∈ S, ∃ f : A → X, Function.Injective f ∧ ∀ a, f a ∈ T ∧ w (f a) = w x)
    {d k n : ℕ} (hk : 0 < k) (hn : k*n ≤ d*Fintype.card A) {m : ℤ}
    (hm : (d : ℤ) * ∑ x ∈ T, w x ≤ k*m) :
    (d : ℤ) * ∑ x ∈ S, w x ≤ k * (if (n : ℤ) ≤ m then m else 0) := by
  split
  · exact (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hst
      (fun x _ _ => hw x)) (by positivity)).trans hm
  next hlt =>
    rw [sum_eq_zero (s := S), mul_zero, mul_zero]
    intro x hx
    by_contra he
    have hu : 1 ≤ w x := by have := hw x; omega
    obtain ⟨f, hf, he⟩ := h x hx
    have hcard : (Fintype.card A : ℤ) ≤ ∑ y ∈ T, w y := by
      calc
        _ = ∑ _y ∈ univ.image f, (1 : ℤ) := by simp [card_image_of_injective _ hf]
        _ ≤ ∑ y ∈ univ.image f, w y := sum_le_sum (by
          rintro _ hy
          obtain ⟨a, _, rfl⟩ := mem_image.mp hy
          exact (he a).2.symm ▸ hu)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
          rintro _ hy
          obtain ⟨a, _, rfl⟩ := mem_image.mp hy
          exact (he a).1) (fun y _ _ => hw y)
    apply hlt
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < k by exact_mod_cast hk)
    exact (show (k : ℤ)*n ≤ (d : ℤ)*Fintype.card A by exact_mod_cast hn).trans
      ((mul_le_mul_of_nonneg_left hcard (by positivity)).trans hm)

variable [Fintype H] [Fintype X] [Finite G]

theorem orbit_certificate {A : Type} [Fintype A] (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (i : H →* G) (hi : Function.Injective i) (φ : X →* Dual H)
    {S T : Finset X} (hst : S ⊆ T)
    (hs : ∀ x ∈ S, ∀ y, Subgroup.zpowers y = Subgroup.zpowers x → y ∈ S)
    {d k n : ℕ} (hk : 0 < k) (hn : k*n ≤ d*Fintype.card A)
    (hb : ∀ ⦃s v⦄, Local ρ s v →
      (d : ℤ) * ∑ x ∈ T, weight (v ∘ i) (φ x) ≤ k*multiplicity M s)
    (ho : ∀ ⦃s v⦄, Local ρ s v →
      ∀ x ∈ S, ∃ f : A → X, Function.Injective f ∧ ∀ a, f a ∈ T ∧
        weight (v ∘ i) (φ (f a)) = weight (v ∘ i) (φ x)) :
    (d : ℝ) * S.card / (k * (Nat.card H : ℝ)) ≤ certifiedDensity M n := by
  choose v hv using local_exists ρ hρ
  have ha := (character_mass ρ hρ v hv i hi φ S hs).mul d
  refine le_trans (le_of_eq ?_) (ha.certify M hk ?_)
  · have hh : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
    have hp : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
    field_simp
  intro s
  exact orbit_bound hst _ (fun x => weight_nonneg _ _) (ho (hv s)) hk hn (hb (hv s))

end TruthMines.ZetaMultiplicity.Heilbronn
