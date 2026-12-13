module

public import TruthMines.ZetaMultiplicity.Excess
public import TruthMines.ZetaMultiplicity.Continuation
public import TruthMines.ZetaMultiplicity.Proportion
public import TruthMines.ZetaMultiplicity.RiemannVonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Large multiplicities for special linear groups in characteristic two

When the automorphism group contains the special linear group in
dimension two over a field with `q ≥ 4` elements in characteristic two,
a proportion at least `(q+1)(q-2)/(2q(q-1))` of the nontrivial zeros
have multiplicity at least `q+1`. Here we count with multiplicities
and take lower density by absolute height.
-/

@[expose] public noncomputable section

open Filter Real Topology
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable (M : Type) [Field M] [NumberField M]

theorem total_limit : Tendsto (heightCount (multiplicity M)) atTop atTop := by
  have hp : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  refine ((riemannVonMangoldt M).pos_mul_atTop (by positivity) scale_top).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact div_mul_cancel₀ _ (scale_pos hx).ne'

namespace Split

variable {M} {F : Type} [Field F] [CharP F 2] [Fintype F]

/-- The expected mass of the representations of degree `q+1`. -/
def bound (q : ℝ) : ℝ := (q + 1) * (q - 2) / (2 * q * (q - 1))

theorem bound_pos {q : ℝ} (hq : 2 < q) : 0 < bound q :=
  div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

private lemma leading {q d b m : ℝ} (hq : 2 < q) (hm : 0 < m)
    (hb : (q - 1) * q * b = m) (hd : 2 * (q - 1) * d = m) :
    (q + 1) * (d / π - b / π) / (m / π) = bound q := by
  have hp : 0 < q := by linarith
  have ht : 0 < q - 1 := by linarith
  have hb' : b = m / ((q - 1) * q) := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  have hd' : d = m / (2 * (q - 1)) := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  rw [hb', hd', bound]
  field_simp

/-- A lower bound for the proportion of zeros of multiplicity at least `q+1`.
No holomorphy conjecture on irreducible Artin L-functions is needed. -/
theorem density (ρ : SL(2, F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (hq : 2 < Fintype.card F) :
    bound (Fintype.card F : ℝ) ≤ liminf (proportion M (Fintype.card F + 1)) atTop := by
  obtain ⟨B, D, iB, iD, hb, hd, he⟩ := excess ρ hρ
  have hp : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  have ht := (((riemannVonMangoldt D).sub (riemannVonMangoldt B)).const_mul
    ((Fintype.card F : ℝ) + 1)).div (riemannVonMangoldt M) (by positivity)
  have heq : (Fintype.card F : ℝ) - 1 = Fintype.card Fˣ := by
    rw [card_field]; push_cast; ring
  rw [leading (by exact_mod_cast hq) hp (by rw [heq]; exact_mod_cast hb)
    (by rw [heq]; exact_mod_cast hd)] at ht
  apply lower_density M _ ht
  filter_upwards [eventually_gt_atTop 1, (total_limit M).eventually
    (eventually_gt_atTop 0)] with x hx hs
  rw [Pi.div_apply, ← sub_div, ← mul_div_assoc, div_div_div_cancel_right₀ (scale_pos hx).ne']
  exact div_le_div_of_nonneg_right (he x) hs.le

/-- Zeros realizing the threshold occur at unbounded height. -/
theorem unbounded (ρ : SL(2, F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (hq : 2 < Fintype.card F) (T : ℝ) :
    ∃ z : ℂ, T < |z.im| ∧ 0 < z.re ∧ z.re < 1 ∧
      (Fintype.card F : ℤ) + 1 ≤ zetaOrder M z := by
  simpa only [Nat.cast_succ] using
    high_unbounded M _ (Nat.succ_pos _) (total_limit M)
      ((bound_pos (by exact_mod_cast hq)).trans_le (density ρ hρ hq)) T

/-- The order bound applies to the actual meromorphic continuation. -/
theorem high_zeros (ρ : SL(2, F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (hq : 2 < Fintype.card F) (T : ℝ) :
    ∃ z : ℂ, T < |z.im| ∧ 0 < z.re ∧ z.re < 1 ∧ zeta M z = 0 ∧
      (Fintype.card F : WithTop ℤ) + 1 ≤ meromorphicOrderAt (zeta M) z := by
  obtain ⟨z, ht, hl, hu, hm⟩ := unbounded ρ hρ hq T
  have hn : z ≠ 1 := by rintro rfl; simp at hu
  refine ⟨z, ht, hl, hu, by_contra (fun he => ?_), ?_⟩
  · rw [(order_zero_iff M hn).mpr he] at hm
    omega
  · rw [zeta_order]
    exact_mod_cast hm

end Split
end TruthMines.ZetaMultiplicity
