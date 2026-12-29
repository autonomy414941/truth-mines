module

public import TruthMines.Results.ZetaMultiplicity.Aramata

/-!
# Equality in the Aramata–Brauer order bound

Attaining the maximal possible average forces all values of the
Heilbronn character to equal its degree. Conversely, constant values
on a subgroup force equality of zeta orders in the corresponding
intermediate field.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Heilbronn

private theorem average_max {ι : Type} [Fintype ι] {f : ι → qbar} {m : ℤ}
    (hb : ∀ i, ‖f i‖ ≤ (m : ℝ))
    (he : (Nat.card ι : qbar) * (m : qbar) = ∑ i, f i) (i : ι) : f i = (m : qbar) := by
  let v (i : ι) := qbar.val (f i)
  have h (i : ι) : (v i).re ≤ (m : ℝ) :=
    (Complex.re_le_norm _).trans (hb i)
  have hs : ∑ i, (v i).re = ∑ _ : ι, (m : ℝ) := by
    rw [← Complex.re_sum, show ∑ i, v i = qbar.val (∑ i, f i) from (map_sum _ _ _).symm, ← he]
    simp [Nat.card_eq_fintype_card]
  have hi := (Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp hs i (Finset.mem_univ _)
  have him := Complex.abs_re_eq_norm.mp
    ((Complex.abs_re_le_norm (v i)).antisymm ((hb i).trans (hi ▸ le_abs_self _)))
  apply qbar.val.injective
  rw [map_intCast]
  exact Complex.ext (by simpa [v] using hi) (by simpa [v] using him)

variable {K E L : IntermediateField ℚ ℂ} [NumberField K] [NumberField E] [NumberField L]
    [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]
    {G : Type} [Group G] [Finite G]

omit [ComplexTheory] [Reciprocity] [Thesis.LTheory] in
theorem theta_out [(GKrel K L).Normal] (s : ℂ) (g : GK K) :
    theta K L s (g : GK K ⧸ GKrel K L).out = theta K L s g := by
  unfold theta
  apply Finset.sum_congr rfl
  intro i hi
  have he := (g : GK K ⧸ GKrel K L).out_eq
  have hh := congrArg (i.rep.quotient (GKrel K L) ((mem_spectrum _).mp hi)).character he
  rw [character_quotient, character_quotient] at hh
  rw [← i.character_rep, hh]

theorem saturated (e : K ≤ L) (π : GK K →* G) (hπ : Function.Surjective π)
    (hk : GKrel K L = π.ker) {s : ℂ} (hs : s ≠ 1) (he : zetaOrder K s = zetaOrder L s)
    (g : GK K) : theta K L s g = (zetaOrder L s : qbar) := by
  let := normal π hk
  let := Fintype.ofFinite (GK K ⧸ GKrel K L)
  have ha := theta_average (K := K) (L := L) s
  rw [he] at ha
  rw [← theta_out]
  exact average_max (fun y : GK K ⧸ GKrel K L => bound e π hπ hk hs y.out) ha _

theorem order_eq [(GKrel K L).Normal] {s : ℂ}
    (ha : ∀ g, theta K L s g = (zetaOrder L s : qbar)) :
    zetaOrder K s = zetaOrder L s := by
  let := Fintype.ofFinite (GK K ⧸ GKrel K L)
  have he := theta_average (K := K) (L := L) s
  simp only [ha, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at he
  exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') he

end TruthMines.ZetaMultiplicity.Heilbronn
