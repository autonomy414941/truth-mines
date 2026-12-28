module

public import TruthMines.Results.ZetaMultiplicity.Heilbronn
public import TruthMines.Results.ZetaMultiplicity.FixedFields
import all TruthMines.Results.ZetaMultiplicity.RelativeOrders
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Bounding the local character by its value at one

Each element belongs to a cyclic subgroup. Over the corresponding
intermediate field all the relevant irreducibles have dimension one,
so the coefficients of the restricted character are nonnegative.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {K E L : IntermediateField ℚ ℂ} [NumberField K] [NumberField E] [NumberField L]

theorem norm_integer (n : ℤ) : ‖(n : qbar)‖ = |(n : ℝ)| := by
  change ‖qbar.val (n : qbar)‖ = _
  rw [map_intCast, Complex.norm_intCast]

variable [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

theorem abelian_bound [(GKrel K L).Normal] (e : K ≤ L)
    (hc : commutator (GK K) ≤ GKrel K L) {s : ℂ} (hs : s ≠ 1) (g : GK K) :
    ‖theta K L s g‖ ≤ (zetaOrder L s : ℝ) := by
  rw [order_sum e, Int.cast_sum]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro i hi
  have hd := i.irred.dim_of_commutator_le (hc.trans ((mem_spectrum _).mp hi))
  obtain ⟨χ, hχ⟩ := i.rep.exists_toArtin hd
  have hn := (isAdditive_ordL ∅ s).congr hχ
  have hu : ‖χ g‖ = 1 := by
    apply IsOfFinOrder.norm_eq_one
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨orderOf χ, χ.orderOf_pos, by rw [← CFT.Char.pow_apply, pow_orderOf_eq_one]; rfl⟩
  have hp := char_nonneg χ hs
  rw [norm_mul, ← i.character_rep, hχ, Char.toArtin_character, hu, mul_one, hn, hd]
  rw [norm_integer, abs_of_nonneg (by exact_mod_cast hp)]
  simp

variable {G : Type} [Group G]

omit [ComplexTheory] [Reciprocity] [Thesis.LTheory] [NumberField K] [NumberField E] [NumberField L] in
theorem quotient_ker (π : GK K →* G) (hπ : Function.Surjective π) (hk : GKrel K L = π.ker) (e : K ≤ E)
    {H : Subgroup G} (hE : GKrel K E = H.comap π) :
    ∃ f : GK E →* H, Function.Surjective f ∧ GKrel E L = f.ker := by
  let f : GK E →* H := (π.comp (inclusion_GK e)).codRestrict H (fun x => by
    change inclusion_GK e x ∈ H.comap π
    rw [← hE]
    exact x.property)
  refine ⟨f, ?_, ?_⟩
  · intro y
    obtain ⟨g, hg⟩ := hπ y
    have hm : g ∈ GKrel K E := by rw [hE, Subgroup.mem_comap, hg]; exact y.property
    exact ⟨⟨g.val, hm⟩, Subtype.ext hg⟩
  ext x
  change inclusion_GK e x ∈ GKrel K L ↔ f x = 1
  rw [hk]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

omit [ComplexTheory] [Reciprocity] [Thesis.LTheory] [NumberField K] [NumberField L] in
theorem normal (π : GK K →* G) (hk : GKrel K L = π.ker) : (GKrel K L).Normal := by
  rw [hk]
  infer_instance

theorem bound [Finite G] (e : K ≤ L) (π : GK K →* G) (hπ : Function.Surjective π)
    (hk : GKrel K L = π.ker) {s : ℂ} (hs : s ≠ 1) (g : GK K) :
    ‖theta K L s g‖ ≤ (zetaOrder L s : ℝ) := by
  let H := Subgroup.zpowers (π g)
  obtain ⟨E, iE, h, hE, _⟩ := fixed_field e π hπ hk H
  have hL : E ≤ L := by
    apply (GKrel_le_iff e).mp
    rw [hk, hE]
    exact Subgroup.comap_mono (show (⊥ : Subgroup G) ≤ H from bot_le)
  obtain ⟨f, _, hf⟩ := quotient_ker π hπ hk h hE
  let := normal π hk
  let := normal f hf
  have hg : g ∈ GKrel K E := by
    rw [hE]
    exact Subgroup.mem_zpowers (π g)
  let x : GK E := ⟨g.val, hg⟩
  change ‖theta K L s (inclusion_GK h x)‖ ≤ _
  rw [restriction h hL]
  apply abelian_bound hL _ hs
  rw [hf]
  exact Abelianization.commutator_subset_ker f

end TruthMines.ZetaMultiplicity.Heilbronn
