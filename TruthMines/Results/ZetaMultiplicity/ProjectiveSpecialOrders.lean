module

public import TruthMines.Results.ZetaMultiplicity.CriticalOrders
public import TruthMines.Results.ZetaMultiplicity.Tetrahedral
import all TruthMines.Results.ZetaMultiplicity.Density
import all TruthMines.Results.ZetaMultiplicity.Heilbronn
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticContinuation
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory

/-!
# Orders for Odd PSL₂ Actions and Fixed Fields

Maximal dihedral fixed fields, odd permutation characters, refined toral estimates, regular actions, tetrahedral refinements, `Odd.frequent_irreducible`, `Odd.regular_orders`, `Odd.dihedral_fixed_orders`, and `Odd.tetrahedral_orders`.
-/

@[expose] public noncomputable section
/-!
## Maximality for the dihedral fixed fields

A direct argument in dimension two. If a proper overgroup contains a
matrix g outside the normalizer, compare g diag(t,1/t) g as t varies.
Each of the four possible off-diagonal products accounts for at most
four values of t. This rules out the overgroup as soon as q−1 exceeds 16.
-/

section

open Matrix Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F]

private theorem comap_D : (D F).comap (proj F) = dihedral F := by
  rw [D, Subgroup.comap_map_eq]
  apply sup_of_le_left
  intro g hg
  rcases proj_ker.mp hg with rfl | rfl
  · exact (dihedral F).one_mem
  · exact .inl ⟨-1, upper_neg_one⟩

/-- The projective dihedral subgroup is not normal. -/
theorem not_normal (F : Type*) [Field F] : ¬ (D F).Normal := by
  intro hn
  have hh := hn.comap (proj F)
  rw [comap_D] at hh
  have he := hh.conj_mem _ J_mem (upper 1 1)
  rw [upper_inv, inv_one] at he
  let w := upper (1 : Fˣ) 1 * J F * upper 1 (-1)
  have hc : w 1 0 ≠ 0 := by
    change ((upper (1 : Fˣ) 1).val * (J F).val * (upper (1 : Fˣ) (-1)).val) 1 0 ≠ 0
    simp [J, form, upper, Matrix.mul_apply, Fin.sum_univ_two]
  have ha : w 0 0 ≠ 0 := by
    change ((upper (1 : Fˣ) 1).val * (J F).val * (upper (1 : Fˣ) (-1)).val) 0 0 ≠ 0
    simp [J, form, upper, Matrix.mul_apply, Fin.sum_univ_two]
  rcases he with (⟨a, he⟩ | ⟨a, he⟩)
  · exact hc (congrArg (fun g : SL(2,F) => g 1 0) he.symm)
  · exact ha (congrArg (fun g : SL(2,F) => g 0 0) he.symm)

private theorem off_formula (g : SL(2,F)) (t : Fˣ) :
    off (g * upper t 0 * g) = off g * (g 0 0 * t + g 1 1 * ↑t⁻¹)^2 := by
  change (g.val * (upper t 0).val * g.val) 0 1 * (g.val * (upper t 0).val * g.val) 1 0 = _
  simp [off, upper, Matrix.mul_apply, Fin.sum_univ_two]
  ring

variable [Fintype F]

private theorem small_field {H : Subgroup SL(2,F)} (hq : Fintype.card F % 4 = 3)
    (hH : dihedral F < H) (hne : H ≠ ⊤) : Fintype.card F ≤ 17 := by
  obtain ⟨g, hg, ho⟩ := IsConcreteLE.exists_of_lt hH
  obtain ⟨ha, hm⟩ := nonzero_entries hH.le hq hne hg ho
  let S : Finset F := {0, -1, off g, -1 - off g}
  have hh : S.card ≤ 4 := by
    refine (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
      (Nat.add_le_add_right ((card_insert_le ..).trans ?_) _)) _)
    rw [card_singleton]
  have hs : Fintype.card Fˣ ≤ 4 * S.card := by
    apply four_to_one (d := g 1 1) ha hm
    intro t
    rw [← off_formula]
    exact four_values hH.le hq hne hg ho (H.mul_mem (H.mul_mem hg (diag_mem hH.le t)) hg)
  rw [card_field F]
  omega

/-- Maximality of the projective normalizer, without a subgroup classification. -/
theorem maximal (hq : Fintype.card F % 4 = 3) (hl : 17 < Fintype.card F) :
    IsCoatom (D F) := by
  have hs : Function.Surjective (proj F) := QuotientGroup.mk'_surjective _
  have hi := Subgroup.comap_injective hs
  constructor
  · intro h
    exact not_normal F (by rw [h]; infer_instance)
  intro H hh
  have he : (D F).comap (proj F) < H.comap (proj F) :=
    lt_of_le_of_ne (Subgroup.comap_mono hh.le) (fun h => hh.ne (hi h))
  rw [comap_D] at he
  apply hi
  rw [Subgroup.comap_top]
  exact by_contra (fun hn => hl.not_ge (small_field hq he hn))

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Two permutation-character identities for PSL₂

Translations remove the distinct-eigenvalue terms from the Borel.
For the second identity we use that all elements in the nontrivial
Weyl coset are conjugate to the three involutions in a four group.
-/

section

open Matrix Finset
open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F % 4 = 3)
  (f : SL(2,F) → ℤ) (hf : ∀ {g h}, IsConj g h → f g = f h)

include hq hf in
private theorem borel_sum (hn : ∀ g, f (-g) = f g) :
    (∑ g : borel F, f g) - Fintype.card F * ∑ g : torus F, f g =
      2 * ((∑ g : translations F, f g) - Fintype.card F * f 1) := by
  have h : (-1 : Fˣ) ≠ 1 := fun e => signs_ne hq (congrArg Units.val e)
  have he : ∑ b : F, f (upper (-1) b) = ∑ b : F, f (upper 1 b) := by
    refine Fintype.sum_equiv (Equiv.neg F) _ _ (fun b => ?_)
    change f (upper (-1) b) = f (upper 1 (-b))
    rw [← hn (upper 1 (-b)), ← upper_neg, neg_neg]
  rw [← Equiv.sum_comp borelEquiv, ← Equiv.sum_comp translationsEquiv,
    ← Equiv.sum_comp torusEquiv, Fintype.sum_prod_type]
  change (∑ a : Fˣ, ∑ b : F, f (upper a b)) - Fintype.card F * ∑ a : Fˣ, f (upper a 0) =
    2 * ((∑ b : F, f (upper 1 b)) - Fintype.card F * f 1)
  rw [mul_sum, ← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ (1 : Fˣ)),
    sum_eq_single_of_mem (-1) (mem_erase.mpr ⟨h, mem_univ _⟩)]
  · rw [he, upper_one, upper_neg_one, hn]
    ring
  · intro a ha hne
    simp [fun b => hf (conj_upper a (mem_erase.mp ha).1 hne b)]

include hq hf in
private theorem dihedral_sum :
    (∑ g : dihedral F, f g) = (∑ g : torus F, f g) + Fintype.card Fˣ * f (J F) := by
  have hh (a : Fˣ) : IsConj (J F) (anti a) := by
    have h : (0 : F)^2 + (a : F) * (-↑a⁻¹) = -1 := by simp
    have he : form 0 (a : F) (-↑a⁻¹) h = anti a := by
      apply Subtype.ext
      simp [anti, form]
    rw [← he]
    exact form_conj hq h
  rw [← Equiv.sum_comp dihedralEquiv, ← Equiv.sum_comp torusEquiv, Fintype.sum_sum_type]
  change (∑ a : Fˣ, f (upper a 0)) + (∑ a : Fˣ, f (anti a)) = (∑ a : Fˣ, f (upper a 0)) + _
  simp [fun a => (hf (hh a)).symm]

private theorem sum_lift (x : PSL(2,F)) (H : Subgroup SL(2,F)) [Fintype H] :
    ∑ y : H, (transporters x (proj F y) : ℤ) =
      Nat.card H * (fixed x (H.map (proj F)) : ℤ) := by
  exact_mod_cast sum_transporters_map (proj F) x H

include hq in
theorem borel_relation (x : PSL(2,F)) :
    2 * fixed x ⊥ + Fintype.card Fˣ * fixed x (B F) =
      2 * fixed x (U F) + Fintype.card Fˣ * fixed x (T F) := by
  have he := borel_sum hq (fun y => (transporters x (proj F y) : ℤ))
    (fun {_ _} h => congrArg Nat.cast (transporters_conj x ((proj F).map_isConj h)))
    (fun y => by rw [proj_neg])
  rw [sum_lift, sum_lift, sum_lift, map_one, transporters_one, card_borel,
    card_torus, card_translations] at he
  push_cast at he
  apply_fun (Nat.cast : ℕ → ℤ) using Nat.cast_injective
  push_cast
  apply mul_left_cancel₀ (show (Fintype.card F : ℤ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  unfold U B T
  linear_combination he

include hq in
theorem dihedral_relation :
    ∃ V : Subgroup PSL(2,F), ∀ x : PSL(2,F),
      6 * fixed x (D F) + fixed x ⊥ = 3 * fixed x (T F) + 4 * fixed x V := by
  obtain ⟨V, hv⟩ := klein hq
  refine ⟨V, fun x => ?_⟩
  have he := dihedral_sum hq (fun y => (transporters x (proj F y) : ℤ))
    (fun {_ _} h => congrArg Nat.cast (transporters_conj x ((proj F).map_isConj h)))
  rw [sum_lift, sum_lift, card_dihedral, card_torus] at he
  push_cast at he
  have h : 2 * fixed x (D F) = fixed x (T F) + transporters x (proj F (J F)) := by
    apply_fun (Nat.cast : ℕ → ℤ) using Nat.cast_injective
    push_cast
    apply mul_left_cancel₀ (show (Fintype.card Fˣ : ℤ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
    unfold D T
    linear_combination he
  specialize hv x
  rw [transporters_one] at hv
  omega

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## An integral restriction on the zeta orders of three subfields

For q congruent to seven modulo eight the order at a zero of the
dihedral fixed field, doubled, is congruent modulo four to the sum
of the orders for the translation and Borel fixed fields. In
particular, a simple zero requires at least two units in that sum.
-/

section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem residue {n : ℕ} (hn : n % 8 = 6) {a b c d m v : ℤ}
    (h₁ : 2*m + n*b = 2*a + n*c) (h₂ : 6*d + m = 3*c + 4*v) :
    4 ∣ 2*d - a - b := by
  let k := (↑(n / 8) : ℤ)
  have he : (n : ℤ) = 8*k + 6 := by omega
  rw [he] at h₁
  have hh : 6*(2*d - a - b) = 8*(v - a - k*(c-b)) := by linear_combination 2*h₂ - h₁
  omega

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
  (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (hq : Fintype.card F % 8 = 7)

include hρ hq

/-- An order congruence valid on the entire complex plane, even at the pole. -/
theorem four_divides (s : ℂ) :
    4 ∣ 2 * zetaOrder (subfield ρ (D F)) s - zetaOrder (subfield ρ (U F)) s -
      zetaOrder (subfield ρ (B F)) s := by
  have h : Fintype.card F % 4 = 3 := by omega
  obtain ⟨V, hV⟩ := dihedral_relation h
  have h₁ := order_identity ρ hρ ⊥ (B F) (U F) (T F) 2 (Fintype.card Fˣ) 2
    (Fintype.card Fˣ) (borel_relation h) s
  have h₂ := order_identity ρ hρ (D F) ⊥ (T F) V 6 1 3 4
    (fun g => by simpa only [one_mul] using hV g) s
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul] at h₁ h₂
  exact residue (by rw [Fintype.card_units]; omega) h₁ h₂

theorem pointwise (s : ℂ) :
    2 * multiplicity (subfield ρ (D F)) s - multiplicity (subfield ρ (U F)) s -
      multiplicity (subfield ρ (B F)) s ≤ 2 * large 2 (multiplicity (subfield ρ (D F))) s := by
  have he : 4 ∣ 2 * multiplicity (subfield ρ (D F)) s - multiplicity (subfield ρ (U F)) s -
      multiplicity (subfield ρ (B F)) s := by
    by_cases hz : 0 < s.re ∧ s.re < 1
    · simpa only [multiplicity, ite_eq_left hz] using four_divides ρ hρ hq s
    · simp [multiplicity, hz]
  have ha := multiplicity_nonneg (subfield ρ (U F)) s
  have hb := multiplicity_nonneg (subfield ρ (B F)) s
  unfold large
  split <;> omega

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Repeated irreducible constituents

The same congruence used for the zero count proves directly that
the complex permutation representation has a repeated constituent.
In particular one need not consult the character table of PSL₂.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

namespace Odd

variable {F : Type} [Field F] [Fintype F] (hq : Fintype.card F % 8 = 7)

private lemma dimension_gap (h : Fintype.card F % 4 = 3) :
    (U F).index + (B F).index < 2 * (D F).index := by
  have ha := (U F).card_mul_index
  have hb := congrArg (2 * ·) (B F).card_mul_index
  have hd := (D F).card_mul_index
  rw [card_translations_image] at ha
  rw [← mul_assoc, card_B h, mul_assoc] at hb
  rw [card_D h] at hd
  have h₁ := ha.trans hd.symm
  have h₂ : Fintype.card F * (B F).index = 2 * (D F).index := by
    apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Fˣ))
    rw [hb, ← hd, mul_left_comm]
  apply Nat.lt_of_mul_lt_mul_left (a := Fintype.card F)
  rw [mul_add, h₁, h₂, ← add_mul, ← mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ (Nat.pos_of_ne_zero ((D F).index_ne_zero_of_finite))
  rw [Split.card_field F]
  have := Fintype.card_pos (α := Fˣ)
  omega

include hq

/-- A repeated constituent in the unordered-pair permutation representation. -/
theorem repeated [TopologicalSpace PSL(2,F)] [DiscreteTopology PSL(2,F)] :
    ∃ i : Irr ℂ PSL(2,F), 2 ≤ (cosetRep (D F)).mult i := by
  have h : Fintype.card F % 4 = 3 := by omega
  obtain ⟨V, hV⟩ := dihedral_relation h
  by_contra! hne
  have hm : ((cosetRep (D F)).copies 2).mult ≤
      ((cosetRep (U F)).prod (cosetRep (B F))).mult := by
    intro i
    have h₁ := mult_identity ⊥ (B F) (U F) (T F) 2 (Fintype.card Fˣ) 2 (Fintype.card Fˣ)
      (borel_relation h) i
    have h₂ := mult_identity (D F) ⊥ (T F) V 6 1 3 4
      (fun x => by simpa only [one_mul] using hV x) i
    have he : 4 ∣ 2 * ((cosetRep (D F)).mult i : ℤ) - (cosetRep (U F)).mult i -
        (cosetRep (B F)).mult i := by
      apply residue (n := Fintype.card Fˣ) (m := (cosetRep (⊥ : Subgroup PSL(2,F))).mult i)
        (c := (cosetRep (T F)).mult i) (v := (cosetRep V).mult i)
        (by rw [Fintype.card_units]; omega)
      · exact_mod_cast h₁
      · rw [one_mul] at h₂
        exact_mod_cast h₂
    rw [mult_copies, mult_prod]
    specialize hne i
    clear h₁ h₂
    obtain ⟨k, hk⟩ := he
    have hu := Int.natCast_nonneg ((cosetRep (U F)).mult i)
    have hb := Int.natCast_nonneg ((cosetRep (B F)).mult i)
    have hk0 : k ≤ 0 := by omega
    have hx : 2 * ((cosetRep (D F)).mult i : ℤ) ≤ (cosetRep (U F)).mult i + (cosetRep (B F)).mult i := by omega
    exact_mod_cast hx
  apply (dimension_gap h).not_ge
  simpa only [dim_copies, dim_prod, cosetRep, dim_perm] using dim_le_of_mult_le _ _ hm

end Odd
end TruthMines.ZetaMultiplicity

end

/-!
## Multiple zeros of the zeta function of a dihedral fixed field

Let a projective special linear group PSL₂(q) act faithfully on a number
field, where q is seven modulo eight. In the fixed field of the split
torus normalizer the weighted lower density of multiple nontrivial
zeros is at least (q−1)/(2q).
-/

section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private lemma leading_odd {q a b d m : ℝ} (hq : 1 < q) (hm : 0 < m)
    (ha : q * a = m) (hb : (q - 1) * q * b = 2 * m) (hd : (q - 1) * d = m) :
    (2 * d - a - b) / (2 * d) = (q - 1) / (2 * q) := by
  have hp : 0 < q := by linarith
  have ht : 0 < q - 1 := by linarith
  have ha' : a = m / q := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  have hb' : b = 2 * m / ((q-1)*q) := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  have hd' : d = m / (q-1) := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  rw [ha', hb', hd']
  field_simp
  ring

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
  (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (hq : Fintype.card F % 8 = 7)

include hρ hq

theorem dihedral_certificate :
    ((Fintype.card F : ℝ) - 1) / (2 * Fintype.card F) ≤
      certifiedDensity (subfield ρ (D F)) 2 := by
  have h : Fintype.card F % 4 = 3 := by omega
  have ha := subfield_degree ρ hρ (U F)
  have hb := congrArg (2 * ·) (subfield_degree ρ hρ (B F))
  have hd := subfield_degree ρ hρ (D F)
  rw [card_translations_image] at ha
  rw [← mul_assoc, card_B h] at hb
  rw [card_D h] at hd
  have heq : (Fintype.card F : ℝ) - 1 = Fintype.card Fˣ := by
    rw [Split.card_field]; push_cast; ring
  have hm : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  have hq' : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hc := ((((HasMass.zeta (subfield ρ (D F))).mul 2).sub (HasMass.zeta
    (subfield ρ (U F)))).sub (HasMass.zeta (subfield ρ (B F)))).certify
      (subfield ρ (D F)) (n := 2) (k := 2) (by decide)
      (by intro s; push_cast; exact pointwise ρ hρ hq s)
  push_cast at hc
  rwa [leading_odd hq' hm (by exact_mod_cast ha) (by rw [heq]; exact_mod_cast hb)
    (by rw [heq]; exact_mod_cast hd)] at hc

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## The fixed field of the split torus normalizer

For q congruent to seven modulo eight and q ≥ 23, maximality
and nonnormality of the stabilizer make this a primitive non-Galois
extension of the field fixed by PSL₂(q).
-/

section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
  (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (hq : Fintype.card F % 8 = 7)

include hρ hq

/-- The extension is primitive and non-Galois for every q in the family except seven. -/
theorem primitive (hl : 23 ≤ Fintype.card F) :
    subfield ρ ⊤ ⋖ subfield ρ (D F) ∧
    (letI := (IntermediateField.inclusion (base_le ρ (D F))).toAlgebra
     ¬ Normal (subfield ρ ⊤) (subfield ρ (D F))) :=
  ⟨primitive_of_maximal ρ hρ (maximal (by omega) (by omega)),
    not_normal_of_action ρ hρ (not_normal F)⟩

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Bounds from toral pieces

Apply the positive character identity both to zeta orders and to
multiplicities of complex irreducible constituents. It bounds the
loss under passage to the fixed field of H.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin Arith CFT NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] {H : Subgroup PSL(2,F)} {k : ℕ}

private theorem transfer (h : ToralPieces H k)
    {K Γ : Type} [Field K] [CharZero K] [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] (π : Γ → PSL(2,F)) (R : Subgroup PSL(2,F) → Artin K Γ)
    (hR : ∀ I g, (R I).character g = (fixed (π g) I : K))
    (f : Artin K Γ → ℤ) (hf : IsAdditive f)
    (m : Subgroup PSL(2,F) → ℤ) (hm : ∀ I, f (R I) = m I) (hn : ∀ I, 0 ≤ m I) :
    m ⊥ ≤ Nat.card H * m H + k * m (U F) := by
  obtain ⟨A, a, hA⟩ := h.positive
  have hc : (((R H).copies (Nat.card H)).prod ((R (U F)).copies k)).character =
      ((R ⊥).prod (sumOver Finset.univ (fun i => (R (A i)).copies (a i)))).character := by
    simp only [character_prod, character_sumOver, character_copies]
    funext g
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, hR]
    exact_mod_cast hA (π g)
  have he := hf.congr hc
  simp only [hf.prod, hf.sumOver, hf.copies, hm, nsmul_eq_mul] at he
  rw [he]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (Int.natCast_nonneg _) (hn _))

theorem ToralPieces.constituent [TopologicalSpace PSL(2,F)] [DiscreteTopology PSL(2,F)]
    (h : ToralPieces H k) (i : Irr ℂ PSL(2,F)) :
    ((cosetRep (⊥ : Subgroup PSL(2,F))).mult i : ℤ) ≤
      Nat.card H * ((cosetRep H).mult i : ℤ) + k * ((cosetRep (U F)).mult i : ℤ) := by
  have ha : IsAdditive (fun A : Artin ℂ PSL(2,F) => (A.mult i : ℤ)) := by
    refine ⟨?_, fun he => ?_, fun A B => ?_⟩
    · simp
    · exact congrArg Nat.cast ((isAdditive_mult i).congr he)
    · simp
  exact transfer h id cosetRep (fun I g => coset_character g I) _ ha _ (fun _ => rfl)
    (fun _ => Int.natCast_nonneg _)

theorem ToralPieces.orders (h : ToralPieces H k) {M : Type} [Field M] [NumberField M]
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (s : ℂ) :
    multiplicity (subfield ρ ⊥) s ≤
      Nat.card H * multiplicity (subfield ρ H) s + k * multiplicity (subfield ρ (U F)) s := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · let := classFieldTheory
    let := Thesis.assemblyStepLTheory.{0}
    let := Artin.Euler.theory
    obtain ⟨K, iK, π, hπ, he⟩ := simultaneous ρ hρ
    choose E iE eE hE zE using he
    let R : Subgroup PSL(2,F) → Artin qbar (GK K) := fun I => permutation K (E I)
    refine transfer h π R (fun I g => perm_val π hπ (hE I) g) _ (isAdditive_ordL ∅ s)
      (fun I => multiplicity (subfield ρ I) s) ?_ (fun _ => multiplicity_nonneg _ s)
    intro I
    simp only [R, permutation, order_perm (eE I), zE I, multiplicity, ite_eq_left hs]
  · simp [multiplicity, hs]

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## The cost of losing multiplicity in a fixed field

Suppose t divides the difference between a corrected top-field order
m and the translation order a. If m > a but the fixed-field order is
at most n, the inequality m ≤ h n + k a forces (k−1)a ≥ t − h n.
Keeping this gap gives a positive proportion even near the threshold.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem loss {t h k n m a l : ℤ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hn : 0 ≤ n)
    (hk : 1 ≤ k) (ht : h*n < t) (hd : t ∣ m - a) (hb : m ≤ h*l + k*a) (hl : l ≤ n) :
    (t-h*n)*m ≤ (k*t-h*n)*a := by
  have hp := mul_nonneg hh hn
  have ht' : 0 < t := hp.trans_lt ht
  rcases le_or_gt m a with hma | hma
  · exact (mul_le_mul_of_nonneg_left hma (sub_nonneg.mpr ht.le)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub (le_mul_of_one_le_left ht'.le hk) le_rfl) ha)
  have he := Int.le_of_dvd (sub_pos.mpr hma) hd
  have hl' : m ≤ h*n + k*a := hb.trans (add_le_add_left (mul_le_mul_of_nonneg_left hl hh) _)
  linear_combination t * hl' + h*n * he

theorem pointwise_loss {t h k n : ℕ} {m a : ℤ} {l : ℂ → ℤ} {s : ℂ}
    (hk : 1 ≤ k) (ht : h * n < t) (ha : 0 ≤ a)
    (hd : (t : ℤ) ∣ m - a) (hb : m ≤ (h : ℤ)*l s + (k : ℤ)*a) :
    ((t - h*n : ℕ) : ℤ) * m - ((k*t - h*n : ℕ) : ℤ) * a ≤
      ((t - h*n : ℕ) : ℤ) * h * large (n+1) l s := by
  have ht' := ht.le.trans (le_mul_of_one_le_left (Nat.zero_le _) hk)
  rw [Int.natCast_sub ht.le, Int.natCast_sub ht', Int.natCast_mul, Int.natCast_mul]
  have hn := Int.natCast_nonneg n
  have hh := Int.natCast_nonneg (h)
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have ht'' : (h : ℤ) * n < t := by exact_mod_cast ht
  unfold large
  split
  · have h₁ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht''.le)
    have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hk') (mul_nonneg hh hn)) ha
    linear_combination h₁ + h₂
  · rw [mul_zero, sub_nonpos]
    exact loss ha hh hn hk' ht'' hd hb (by omega)

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Comparing the torus to its subgroup of squares

For odd q congruent to one modulo four the projective torus has even
order. We compare its dihedral extension with the one formed from
its subgroup of index two. Both outside cosets consist of conjugates
of the same involution.
-/

section

open Matrix Subgroup
open scoped MatrixGroups Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

private theorem anti_conj {i : Fˣ} (hi : (i : F)^2 = -1) (h₂ : (2 : F) ≠ 0)
    (a : Fˣ) : IsConj (upper i 0) (anti a) := by
  let d := -(2 : F) * a * i
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₂) a.ne_zero) i.ne_zero
  let w : SL(2,F) := ⟨!![(a : F) * d⁻¹, a; (i : F) * d⁻¹, -(i : F)], by
    simp only [det_fin_two_of]
    have he := mul_inv_cancel₀ hd
    dsimp [d] at *
    linear_combination he⟩
  refine ⟨toUnits w, ?_⟩
  change w * upper i 0 = anti a * w
  apply Subtype.ext
  change w.val * (upper i 0).val = (anti a).val * w.val
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp only [w, upper, anti, Matrix.mul_apply, Fin.sum_univ_two, inv_i hi] <;> simp
  · ring
  · linear_combination d⁻¹ * hi
  · linear_combination hi

private theorem anti_eq (a : Fˣ) : diagHom F a * proj F (J F) = proj F (anti a) := by
  have he : J F = anti 1 := by apply Subtype.ext; simp [J, form, anti]
  change proj F (upper a 0) * proj F (J F) = _
  rw [← map_mul, he, upper_anti, mul_one]

variable [Fintype F]

theorem half_torus (hq : Fintype.card F % 4 = 1) :
    ∃ C : Subgroup PSL(2,F), C ≤ T F ∧ 2 * Nat.card C = Nat.card (T F) := by
  have hcy : IsCyclic (T F) := by
    rw [← diag_range]
    exact isCyclic_of_surjective (diagHom F).rangeRestrict (diagHom F).rangeRestrict_surjective
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcy
  refine ⟨zpowers (g.val^2), zpowers_le.mpr ((T F).pow_mem g.property 2), ?_⟩
  have he : orderOf g.val = Nat.card (T F) :=
    (orderOf_submonoid (H := (T F).toSubmonoid) g).trans hg
  have ht := card_T (F := F) (by omega)
  rw [Nat.card_zpowers, orderOf_pow, he, Nat.gcd_eq_right (by omega)]
  omega

theorem reflection (hq : Fintype.card F % 4 = 1) {C : Subgroup PSL(2,F)} (hc : C ≤ T F) :
    ∃ D : Subgroup PSL(2,F), ∀ x : PSL(2,F),
      2 * fixed x D = fixed x C + transporters x (proj F (J F)) := by
  obtain ⟨u, hu⟩ := FiniteField.isSquare_neg_one_iff (F := F) |>.mpr (by omega)
  let i := Units.mk0 u (show u ≠ 0 by rintro rfl; simp at hu)
  have hi : (i : F)^2 = -1 := by rw [sq]; exact hu.symm
  have hh (a : Fˣ) := (proj F).map_isConj (anti_conj hi (two_ne (by omega)) a)
  have hw : IsConj (proj F (upper i 0)) (proj F (J F)) := by
    simpa only [← anti_eq, map_one, one_mul] using hh 1
  apply reflection_coset proj_J_mul
  · intro hm
    have hg := hc hm
    rw [← diag_range] at hg
    obtain ⟨a, ha⟩ := hg
    change proj F (upper a 0) = _ at ha
    rcases proj_eq_iff.mp ha with e | e
    · exact a.ne_zero (congrArg (fun m : SL(2,F) => m 0 0) e)
    · apply a.ne_zero
      exact (show (a : F) = -(0 : F) from congrArg (fun m : SL(2,F) => m 0 0) e).trans neg_zero
  · intro g hg
    replace hg := hc hg
    rw [← diag_range] at hg
    obtain ⟨a, rfl⟩ := hg
    rw [← map_inv, anti_eq]
    change proj F (J F) * proj F (upper a 0) = _
    have he : J F = anti 1 := by apply Subtype.ext; simp [J, form, anti]
    rw [← map_mul, he, anti_upper, one_mul]
  · intro g hg
    replace hg := hc hg
    rw [← diag_range] at hg
    obtain ⟨a, rfl⟩ := hg
    rw [anti_eq]
    exact (hh a).symm.trans hw

/-- The two rotation permutation characters differ by twice an integral character. -/
theorem torus_parity (hq : Fintype.card F % 4 = 1) {C : Subgroup PSL(2,F)} (hc : C ≤ T F) :
    ∃ V W : Subgroup PSL(2,F), ∀ x : PSL(2,F),
      2 * fixed x V + fixed x (T F) = 2 * fixed x W + fixed x C := by
  obtain ⟨V, hV⟩ := reflection hq hc
  obtain ⟨W, hW⟩ := reflection hq (le_refl (T F))
  exact ⟨V, W, fun x => by rw [hV, hW]; omega⟩

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## The exceptional quadratic factor

Let C be the subgroup of index two in the projective torus T, of
order t. After removal of t copies of the relative zeta order for
the quadratic extension between the two affine fixed fields, the
difference between the regular and translation counts is divisible
by 2t.
-/

section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {M : Type} [Field M] [NumberField M]

namespace Odd

variable {F : Type} [Field F] [Fintype F] {C : Subgroup PSL(2,F)} (hc : C ≤ T F)

include hc

theorem affine_card : Nat.card (affine C) = Nat.card C * Fintype.card F := by
  rw [affine, ← Nat.card_congr (affine_pair hc).equiv, Nat.card_prod, card_translations_image]

omit hc in
theorem double_divisibility {c t m a i j x y v w : ℤ} (hc : 2*c = t)
    (hi : c*i + a = m + c*x) (hj : t*j + a = m + t*y) (hv : 2*v + j = 2*w + i) :
    2*t ∣ m - a - t*(x-y) := by
  refine ⟨v-w-(x-y), ?_⟩
  rw [← hc] at hj ⊢
  linear_combination -2 * hi + hj - 2 * c * hv

variable (h₂ : 2 * Nat.card C = Nat.card (T F))
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include h₂ hρ

theorem affine_quadratic (s : ℂ) :
    multiplicity (subfield ρ (affine (T F))) s ≤ multiplicity (subfield ρ (affine C)) s := by
  apply quadratic_fixed ρ hρ
  · exact sup_le_sup_right hc _
  · rw [affine_card hc, affine_card (le_refl _), ← mul_assoc, h₂]

theorem twice_torus (hq : Fintype.card F % 4 = 1) (s : ℂ) :
    2 * (Nat.card (T F) : ℤ) ∣ multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ (U F)) s -
      Nat.card (T F) * (multiplicity (subfield ρ (affine C)) s -
        multiplicity (subfield ρ (affine (T F))) s) := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · simp only [multiplicity, ite_eq_left hs]
    obtain ⟨V, W, h⟩ := torus_parity hq hc
    have h₁ := order_identity ρ hρ C (U F) ⊥ (affine C) (Nat.card C) 1 1 (Nat.card C)
      (fun x => by simpa only [one_mul] using affine_relation hc x) s
    have h₂' := order_identity ρ hρ (T F) (U F) ⊥ (affine (T F)) (Nat.card (T F)) 1 1
      (Nat.card (T F)) (fun x => by simpa only [one_mul] using affine_relation (le_refl (T F)) x) s
    have h₃ := order_identity ρ hρ V (T F) W C 2 1 2 1
      (fun g => by simpa only [one_mul] using h g) s
    norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul] at h₁ h₂' h₃
    exact double_divisibility (by exact_mod_cast h₂) h₁ h₂' h₃
  · simp [multiplicity, hs]

end Odd
end TruthMines.ZetaMultiplicity

end

/-!
## Multiplicities of constituents at the refined threshold

Condition on an irreducible representation instead of a zero.
The exceptional term is now a difference of dimensions of invariants.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

namespace Odd

variable {F : Type} [Field F] [Fintype F] [TopologicalSpace PSL(2,F)] [DiscreteTopology PSL(2,F)]
    {C H : Subgroup PSL(2,F)} {k n : ℕ}

theorem twice_mult (hc : C ≤ T F) (h₂ : 2 * Nat.card C = Nat.card (T F))
    (hq : Fintype.card F % 4 = 1) (i : Irr ℂ PSL(2,F)) :
    2 * (Nat.card (T F) : ℤ) ∣ ((cosetRep (⊥ : Subgroup PSL(2,F))).mult i : ℤ) -
      (cosetRep (U F)).mult i - Nat.card (T F) * (((cosetRep (affine C)).mult i : ℤ) -
        (cosetRep (affine (T F))).mult i) := by
  obtain ⟨V, W, h⟩ := torus_parity hq hc
  have h₁ := mult_identity C (U F) ⊥ (affine C) (Nat.card C) 1 1 (Nat.card C)
    (fun x => by simpa only [one_mul] using affine_relation hc x) i
  have h₂' := mult_identity (T F) (U F) ⊥ (affine (T F)) (Nat.card (T F)) 1 1
    (Nat.card (T F)) (fun x => by simpa only [one_mul] using affine_relation (le_refl (T F)) x) i
  have h₃ := mult_identity V (T F) W C 2 1 2 1 (fun g => by simpa only [one_mul] using h g) i
  simp only [one_mul] at h₁ h₂' h₃
  apply double_divisibility (i := (cosetRep C).mult i) (j := (cosetRep (T F)).mult i)
    (v := (cosetRep V).mult i) (w := (cosetRep W).mult i) (c := Nat.card C)
  · exact_mod_cast h₂
  · exact_mod_cast h₁
  · exact_mod_cast h₂'
  · exact_mod_cast h₃

omit [TopologicalSpace PSL(2,F)] [DiscreteTopology PSL(2,F)] in
theorem affine_index (hc : C ≤ T F) :
    Nat.card C * (affine C).index = (U F).index := by
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := F))
  rw [← mul_assoc, mul_comm _ (Nat.card C), ← affine_card hc, Subgroup.card_mul_index,
    ← card_translations_image, Subgroup.card_mul_index]

theorem ToralPieces.refined_repeated (h : ToralPieces H k) (hk : 1 ≤ k)
    (hq : Fintype.card F % 4 = 1) (ht : Nat.card H * n < 2 * Nat.card (T F))
    (hgap : k * (2 * Nat.card (T F)) - Nat.card H * n + (2 * Nat.card (T F) - Nat.card H * n) <
        (2 * Nat.card (T F) - Nat.card H * n) * Fintype.card F) :
    ∃ i : Irr ℂ PSL(2,F), n + 1 ≤ (cosetRep H).mult i := by
  obtain ⟨C, hc, h₂⟩ := half_torus hq
  let t := Nat.card (T F)
  let d := 2*t - Nat.card H*n
  let b := k*(2*t) - Nat.card H*n
  have he : affine C ≤ affine (T F) := sup_le_sup_right hc _
  by_contra! hne
  have hh : (((cosetRep (⊥ : Subgroup PSL(2,F))).copies d).prod
      ((cosetRep (affine (T F))).copies (d*t))).mult ≤
      (((cosetRep (U F)).copies b).prod ((cosetRep (affine C)).copies (d*t))).mult := by
    intro i
    simp only [mult_prod, mult_copies]
    have hd := twice_mult hc h₂ hq i
    rw [sub_right_comm, ← Nat.cast_ofNat (n := 2) (R := ℤ), ← Nat.cast_mul] at hd
    have hu := (sub_le_self _ (mul_nonneg (Int.natCast_nonneg t)
      (sub_nonneg.mpr (Int.ofNat_le.mpr (coset_antitone he i))))).trans (h.constituent i)
    have hm := pointwise_loss hk ht (Int.natCast_nonneg _) hd (s := (0 : ℂ))
      (l := fun _ => ((cosetRep H).mult i : ℤ)) hu
    have hz : ¬ (↑(n+1 : ℕ) : ℤ) ≤ (cosetRep H).mult i := by exact_mod_cast not_le.mpr (hne i)
    simp only [large, ite_eq_right hz, mul_zero] at hm
    zify
    dsimp [t, d, b]
    linear_combination hm
  have ha := dim_le_of_mult_le _ _ hh
  simp only [dim_prod, dim_copies, cosetRep, dim_perm, Subgroup.index_bot] at ha
  have hc' : t * (affine C).index = 2 * (U F).index := by
    rw [← affine_index hc, ← mul_assoc, h₂]
  rw [mul_assoc d t, show t * (affine (T F)).index = _ from affine_index (le_refl (T F)),
    mul_assoc d t, hc', ← (U F).card_mul_index, card_translations_image,
    ← mul_assoc, ← mul_assoc d 2] at ha
  have hlt : (b + d) * (U F).index < d * Fintype.card F * (U F).index :=
    Nat.mul_lt_mul_of_pos_right hgap (Nat.pos_of_ne_zero (U F).index_ne_zero_of_finite)
  rw [add_mul] at hlt
  rw [mul_comm d 2, mul_assoc 2] at ha
  omega

theorem Tetrahedral.refined_repeated (h : Tetrahedral H) (hq : Fintype.card F % 12 = 1) :
    ∃ i : Irr ℂ PSL(2,F), Fintype.card F / 12 ≤ (cosetRep H).mult i := by
  have ht := card_T (F := F) (by omega)
  have hp := Fintype.one_lt_card (α := F)
  let n := Fintype.card F / 12 - 1
  have hn : n + 1 = Fintype.card F / 12 := by dsimp [n]; omega
  have hd : 2 * Nat.card (T F) - Nat.card H * n = 12 := by rw [h.card]; omega
  rw [← hn]
  apply h.pieces.refined_repeated (by decide) (by omega) (by omega)
  rw [hd, h.card]
  omega

end Odd
end TruthMines.ZetaMultiplicity

end

/-!
## Doubling the toral threshold

The quadratic exception has total mass 1/q of the regular zero count
after multiplication by the torus order. Removing it doubles the
modulus governing the remaining loss of multiplicity.
-/

section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem leading_refined {q t c d b m : ℝ} (hq : 0 < q) (hc : 0 < c) (hd : 0 < d)
    (hm : 0 < m) (he : 2*c = t) :
    (d*(m - t*(m/(c*q) - m/(t*q))) - b*(m/q))/(d*m) = 1 - (b+d)/(d*q) := by
  rw [← he]
  field_simp
  ring

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
  {H : Subgroup PSL(2,F)} {k n : ℕ}

theorem ToralPieces.refined (h : ToralPieces H k) (hk : 1 ≤ k)
    (hq : Fintype.card F % 4 = 1) (ht : Nat.card H * n < 2 * Nat.card (T F))
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    let d := 2 * Nat.card (T F) - Nat.card H * n
    let b := k * (2 * Nat.card (T F)) - Nat.card H * n
    1 - ((b : ℝ) + d) / (d * (Fintype.card F : ℝ)) ≤
      certifiedDensity (subfield ρ H) (n+1) := by
  intro d b
  let t := Nat.card (T F)
  obtain ⟨C, hc, h₂⟩ := half_torus hq
  have hd : 0 < d := Nat.sub_pos_of_lt ht
  have hu := HasMass.fixedField ρ hρ
  have hm := (((hu ⊥).sub (((hu (affine C)).sub (hu (affine (T F)))).mul t)).mul d).sub
    ((hu (U F)).mul b)
  have hh := hm.certify (subfield ρ H) (Nat.mul_pos hd Nat.card_pos) (n := n+1) (fun s => by
    rw [Nat.cast_mul]
    apply pointwise_loss hk ht (multiplicity_nonneg _ _)
    · rw [Nat.cast_mul, Nat.cast_ofNat, sub_right_comm]
      exact twice_torus hc h₂ ρ hρ hq s
    · exact (sub_le_self _ (mul_nonneg (Int.natCast_nonneg _)
        (sub_nonneg.mpr (affine_quadratic hc h₂ ρ hρ s)))).trans (h.orders ρ hρ s))
  rw [Subgroup.card_bot, Nat.cast_one, div_one, affine_card hc, affine_card (le_refl _),
    card_translations_image, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    mul_assoc (d : ℝ), ← Nat.cast_mul (Nat.card H), subfield_degree ρ hρ H] at hh
  have hq' : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hc' : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  have hm' : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  exact le_trans (le_of_eq (leading_refined hq' hc' (by exact_mod_cast hd) hm'
    (by exact_mod_cast h₂ : (2 : ℝ) * Nat.card C = (t : ℝ))).symm) hh

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Large orders in the regular action in odd characteristic

If q is one modulo four then, up to 2/q of the total mass, the
nontrivial zeros in the top field have order at least q−1.
-/

section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {M : Type} [Field M] [NumberField M]

theorem certified_bot {G : Type} [Group G] [Finite G] (ρ : G →* Gal(M/ℚ))
    (hρ : Function.Injective ρ) (n : ℕ) :
    certifiedDensity (subfield ρ ⊥) n = certifiedDensity M n := by
  have he := subfield_degree ρ hρ ⊥
  rw [Subgroup.card_bot, one_mul] at he
  simp only [certifiedDensity, minorants, subfield_bot_multiplicity, he]

namespace Odd

variable {F : Type} [Field F] [Fintype F]

omit [Fintype F] in
theorem trivial_pieces : ToralPieces (⊥ : Subgroup PSL(2,F)) 1 := by
  exact ⟨fun _ => ⊥, fun _ => bot_le, fun x => by simp⟩

theorem regular_certificate (hq : Fintype.card F % 4 = 1)
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    1 - 2 / (Fintype.card F : ℝ) ≤
      certifiedDensity M (Fintype.card F - 1) := by
  have ht := card_T (F := F) (by omega)
  have hp := Fintype.one_lt_card (α := F)
  have hh := trivial_pieces.refined le_rfl hq (n := Fintype.card F - 2)
    (by rw [Subgroup.card_bot]; omega) ρ hρ
  have hd : 2 * Nat.card (T F) - (Fintype.card F - 2) = 1 := by omega
  have he : Fintype.card F - 2 + 1 = Fintype.card F - 1 := by omega
  simpa only [certified_bot ρ hρ, Subgroup.card_bot, he, one_mul, hd, Nat.cast_one, one_add_one_eq_two]
    using hh

end Odd
end TruthMines.ZetaMultiplicity

end

/-!
## The two factors of the torus extension

For q congruent to three modulo four we use the fixed field of the
dihedral group or its quadratic factor, depending on q modulo eight.
One of the factors has an order constrained modulo two by the
translation and Borel orders. This forces the multiplicity threshold
q−1 in the top field.
-/

section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem residue_three {q : ℕ} (hq : q % 8 = 3) {m a b c d v : ℤ}
    (h₁ : 2*m + (↑(q-1 : ℕ) : ℤ)*b = 2*a + (↑(q-1 : ℕ) : ℤ)*c)
    (h₂ : 6*d + m = 3*c + 4*v) :
    4 ∣ 2*(c-d) - a - 3*b := by
  let k := (↑(q / 8) : ℤ)
  have he : (↑(q-1 : ℕ) : ℤ) = 8*k + 2 := by omega
  rw [he] at h₁
  have hh : 6*(2*(c-d) - a - 3*b) = 8*(c - v - 2*b + k*(c-b)) - 4*(a+b) := by
    linear_combination h₁ - 2*h₂
  have hi : 2*(3*d - c - 2*v) = -a + b + 4*k*(b-c) := by
    linarith
  omega

private theorem threshold {t : ℕ} {m a b c w : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : w ≤ c)
    (he : m = a + t*(c-b))
    (hr : 4 ∣ 2*w - a - b ∨ 4 ∣ 2*w - a - 3*b)
    (hp : 0 < 2*w-a-3*b) : 2 * (t : ℤ) ≤ m := by
  have hh : 2 ≤ c-b := by rcases hr with h|h <;> omega
  rw [he, mul_comm 2]
  exact (mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg t)).trans (le_add_of_nonneg_left ha)

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (hq : Fintype.card F % 4 = 3)

include hρ hq

theorem dihedral_orders (s : ℂ) :
    let m := multiplicity (subfield ρ ⊥) s
    let a := multiplicity (subfield ρ (U F)) s
    let b := multiplicity (subfield ρ (B F)) s
    let c := multiplicity (subfield ρ (T F)) s
    let d := multiplicity (subfield ρ (D F)) s
    let w := if Fintype.card F % 8 = 7 then d else c-d
    m = a + Nat.card (T F) * (c-b) ∧ w ≤ c ∧
      (4 ∣ 2*w-a-b ∨ 4 ∣ 2*w-a-3*b) := by
  intro m a b c d w
  have hd : d ≤ c := by
    apply quadratic_fixed ρ hρ (Subgroup.map_mono (Split.torus_le_dihedral F))
    change 2 * Nat.card (T F) = Nat.card (D F)
    rw [card_D hq, Fintype.card_units]
    have := card_T (F := F) (by omega)
    omega
  have hw : w ≤ c := by
    dsimp [w]
    split
    · exact hd
    · exact sub_le_self _ (multiplicity_nonneg _ _)
  by_cases hs : 0 < s.re ∧ s.re < 1
  · have h₁ := order_identity ρ hρ ⊥ (B F) (U F) (T F) 2 (Fintype.card Fˣ) 2
      (Fintype.card Fˣ) (borel_relation hq) s
    rw [Fintype.card_units, Nat.cast_ofNat] at h₁
    refine ⟨?_, hw, ?_⟩
    · have he : Fintype.card F - 1 = 2 * Nat.card (T F) := by
        have := card_T (F := F) (by omega)
        omega
      rw [he, Nat.cast_mul, Nat.cast_ofNat] at h₁
      simp only [m, a, b, c, multiplicity, ite_eq_left hs]
      linarith
    · by_cases hg : Fintype.card F % 8 = 7
      · left
        simpa only [w, a, b, d, multiplicity, ite_eq_left hs, ite_eq_left hg] using
          four_divides ρ hρ hg s
      · right
        obtain ⟨V, hV⟩ := dihedral_relation hq
        have h₂ := order_identity ρ hρ (D F) ⊥ (T F) V 6 1 3 4
          (fun g => by simpa only [one_mul] using hV g) s
        norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul] at h₂
        simp only [w, a, b, c, d, multiplicity, ite_eq_left hs, ite_eq_right hg]
        exact residue_three (q := Fintype.card F) (by omega) h₁ h₂
  · simp [w, m, a, b, c, d, multiplicity, hs]

theorem complement_bound (s : ℂ) :
    let a := multiplicity (subfield ρ (U F)) s
    let b := multiplicity (subfield ρ (B F)) s
    let c := multiplicity (subfield ρ (T F)) s
    let d := multiplicity (subfield ρ (D F)) s
    let w := if Fintype.card F % 8 = 7 then d else c-d
    (Nat.card (T F) : ℤ) * (2*w-a-3*b) ≤
      2 * large (Fintype.card F - 1) (multiplicity (subfield ρ ⊥)) s := by
  intro a b c d w
  have ha : 0 ≤ a := multiplicity_nonneg _ _
  have hb : 0 ≤ b := multiplicity_nonneg _ _
  obtain ⟨he, hw, hr⟩ := dihedral_orders ρ hρ hq s
  have ht := Int.natCast_nonneg (Nat.card (T F))
  have hm := multiplicity_nonneg (subfield ρ ⊥) s
  have hle : (Nat.card (T F) : ℤ) * (2*w-a-3*b) ≤ 2 * multiplicity (subfield ρ ⊥) s := by
    rw [he]
    have hl : 2*w-a-3*b ≤ 2*(c-b) := by change w ≤ c at hw; omega
    exact (mul_le_mul_of_nonneg_left hl ht).trans (by dsimp only [c, b, a] at *; linarith)
  unfold large
  split
  · exact hle
  · rw [mul_zero]
    apply mul_nonpos_of_nonneg_of_nonpos ht
    by_contra! hp
    have hh := threshold ha hb hw he hr hp
    have := card_T (F := F) (by omega)
    omega

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## A uniform threshold for PSL₂ in odd characteristic

For q at least seven, a positive proportion of the zero mass lies
at zeros of multiplicity at least q−1. For q congruent to one modulo
four, the stronger lower bound 1−2/q holds.
-/

section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

private theorem main_term {q m t : ℝ} (ht : 0 < t) (hm : 0 < m) (hq : 2*t+1=q) :
    t*(2*(m/(2*t)) - m/q - 3*(m/(t*q)))/(2*m) = (q-5)/(4*q) := by
  subst q
  field_simp
  ring

include hρ

theorem complement_certificate (hq : Fintype.card F % 4 = 3) :
    ((Fintype.card F : ℝ) - 5) / (4 * Fintype.card F) ≤
      certifiedDensity M (Fintype.card F - 1) := by
  let t := Nat.card (T F)
  let m := Module.finrank ℚ M
  have ht : 2*t+1 = Fintype.card F := card_T (by omega)
  have hd : Nat.card (D F) = 2*t := by rw [card_D hq, Fintype.card_units]; omega
  have hb : Nat.card (B F) = t * Fintype.card F := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [card_B hq, Fintype.card_units, show Fintype.card F - 1 = 2*t by omega, mul_assoc]
  have hu := HasMass.fixedField ρ hρ
  have hw : HasMass (fun s => if Fintype.card F % 8 = 7 then multiplicity (subfield ρ (D F)) s
      else multiplicity (subfield ρ (T F)) s - multiplicity (subfield ρ (D F)) s)
      ((m : ℝ) / (2*t)) := by
    have hh := hu (D F)
    rw [hd, Nat.cast_mul, Nat.cast_ofNat] at hh
    by_cases h : Fintype.card F % 8 = 7
    · simpa only [ite_eq_left h] using hh
    · simp only [ite_eq_right h]
      convert (hu (T F)).sub hh using 1
      change (m : ℝ)/(2*t) = m / (t : ℝ) - (m : ℝ)/(2*t)
      have ht' : (0 : ℝ) < t := by exact_mod_cast Nat.card_pos (α := T F)
      field_simp
      ring
  have hl := ((((hw.mul 2).sub (hu (U F))).sub ((hu (B F)).mul 3)).mul t).certify
    (subfield ρ ⊥) (by decide : 0 < 2) (n := Fintype.card F - 1)
    (fun s => by push_cast; exact complement_bound ρ hρ hq s)
  have he := subfield_degree ρ hρ ⊥
  rw [Subgroup.card_bot, one_mul] at he
  rw [he, certified_bot ρ hρ, card_translations_image, hb, Nat.cast_mul] at hl
  push_cast at hl
  have ht' : (0 : ℝ) < t := by exact_mod_cast Nat.card_pos (α := T F)
  have hm : (0 : ℝ) < m := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := M)
  exact le_trans (le_of_eq (main_term ht' hm (by exact_mod_cast ht)).symm) hl

/-- All odd q, with no restriction on the fixed field of the action. -/
theorem certificate_odd (hq : Fintype.card F % 2 = 1) :
    ((Fintype.card F : ℝ) - 5) / (4 * Fintype.card F) ≤
      certifiedDensity M (Fintype.card F - 1) := by
  rcases show Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 by omega with h|h
  · refine le_trans ?_ (regular_certificate h ρ hρ)
    have ht : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
    field_simp
    linarith
  · exact complement_certificate ρ hρ h

end TruthMines.ZetaMultiplicity.Odd

end

/-!
## Orders in tetrahedral fixed fields

For q congruent to one modulo twelve, the corrected torus estimate
gives order at least (q−1)/12 on a lower proportion (q−3)/(2q)
of the zero mass.
-/

section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd.Tetrahedral

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    {H : Subgroup PSL(2,F)} (h : Tetrahedral H)
    (hq : Fintype.card F % 12 = 1) (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include h hq hρ

theorem refined :
    ((Fintype.card F : ℝ) - 3) / (2 * Fintype.card F) ≤
      certifiedDensity (subfield ρ H) (Fintype.card F / 12) := by
  have ht := card_T (F := F) (by omega)
  have hp := Fintype.one_lt_card (α := F)
  let n := Fintype.card F / 12 - 1
  have hn : n + 1 = Fintype.card F / 12 := by dsimp [n]; omega
  have hd : 2 * Nat.card (T F) - Nat.card H * n = 12 := by rw [h.card]; omega
  have hb : 7 * (2 * Nat.card (T F)) - Nat.card H * n = 6 * Fintype.card F + 6 := by
    rw [h.card]; omega
  have hh := h.pieces.refined (by decide) (by omega) (n := n) (by omega) ρ hρ
  dsimp only at hh
  rw [hn, hd, hb] at hh
  refine le_trans (le_of_eq ?_) hh
  push_cast
  have hp' : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  field_simp
  ring

end TruthMines.ZetaMultiplicity.Odd.Tetrahedral

end

/-!
## Orders for odd PSL₂ actions and primitive fixed fields

For a fixed field we give a constituent multiplicity bound, the weighted lower
proportion, the two frequency conclusions and the conditions making
the extension primitive and nonnormal. The acting group is PSL₂ throughout.
-/

section

open Filter TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin ERH
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include hρ

/-- Order q−1 in the top field for every odd q ≥ 7. -/
theorem regular_orders (hq : Fintype.card F % 2 = 1) (hl : 7 ≤ Fintype.card F)
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta M Z) :
    ((Fintype.card F : ℝ) - 5) / (4 * Fintype.card F) ≤
      liminf (proportion M (Fintype.card F - 1)) atTop ∧
    Frequent Z (Fintype.card F - 1) := by
  have hc := certificate_odd ρ hρ hq
  have hp : (5 : ℝ) < Fintype.card F := by exact_mod_cast (show 5 < Fintype.card F by omega)
  exact ⟨hc.trans (certified_le _ _),
    frequent_of_certified _ hZ ((div_pos (sub_pos.mpr hp) (by positivity)).trans_le hc)⟩

variable [TopologicalSpace PSL(2,F)] [DiscreteTopology PSL(2,F)]

/-- The split torus normalizer gives many double or higher zeros.
The fixed field is primitive and nonnormal for q ≥ 23. -/
theorem dihedral_fixed_orders (hq : Fintype.card F % 8 = 7) :
    (∃ i : Irr ℂ PSL(2,F), 2 ≤ (cosetRep (D F)).mult i) ∧
    ((Fintype.card F : ℝ) - 1) / (2 * Fintype.card F) ≤
      liminf (proportion (subfield ρ (D F)) 2) atTop ∧
    (∀ ⦃Z : ℂ → ℂ⦄, IsDedekindZeta (subfield ρ (D F)) Z → Frequent Z 2) ∧
    (23 ≤ Fintype.card F → subfield ρ ⊤ ⋖ subfield ρ (D F) ∧
      (letI := (IntermediateField.inclusion (base_le ρ (D F))).toAlgebra
       ¬ Normal (subfield ρ ⊤) (subfield ρ (D F)))) := by
  have hc := dihedral_certificate ρ hρ hq
  have hp : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  refine ⟨repeated hq, hc.trans (certified_le _ _), ?_, primitive ρ hρ hq⟩
  intro Z hZ
  exact frequent_of_certified _ hZ ((div_pos (sub_pos.mpr hp) (by positivity)).trans_le hc)

/-- A stabilizer of order twelve for which both the constituent multiplicity
and the threshold on the critical line are at least ⌊q/12⌋. -/
theorem tetrahedral_orders (hq : Fintype.card F % 12 = 1) :
    ∃ H : Subgroup PSL(2,F), Tetrahedral H ∧ Nat.card H = 12 ∧
      (∃ i : Irr ℂ PSL(2,F), Fintype.card F / 12 ≤ (cosetRep H).mult i) ∧
      ((Fintype.card F : ℝ) - 3) / (2 * Fintype.card F) ≤
        liminf (proportion (subfield ρ H) (Fintype.card F / 12)) atTop ∧
      (∀ ⦃Z : ℂ → ℂ⦄, IsDedekindZeta (subfield ρ H) Z → Frequent Z (Fintype.card F / 12)) ∧
      ((Fintype.card F).Prime → Fintype.card F % 24 = 13 →
        (Fintype.card F % 5 = 2 ∨ Fintype.card F % 5 = 3) →
        subfield ρ ⊤ ⋖ subfield ρ H ∧
          (letI := (IntermediateField.inclusion (base_le ρ H)).toAlgebra
           ¬ Normal (subfield ρ ⊤) (subfield ρ H))) := by
  obtain ⟨H, h⟩ := tetrahedral_exists hq
  have hc := h.refined hq ρ hρ
  refine ⟨H, h, h.card, h.refined_repeated hq, hc.trans (certified_le _ _), ?_,
    fun hp h₁ h₂ => h.primitive hp h₁ h₂ ρ hρ⟩
  intro Z hZ
  have hp : (3 : ℝ) < Fintype.card F := by
    have := Fintype.one_lt_card (α := F)
    exact_mod_cast (show 3 < Fintype.card F by omega)
  exact frequent_of_certified _ hZ ((div_pos (sub_pos.mpr hp) (by positivity)).trans_le hc)

end TruthMines.ZetaMultiplicity.Odd

end
