import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Unramified
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace Projection.SelmerResidue

open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical
variable (F : IntermediateField ℚ ℂ) [NumberField F]

variable (W : WeierstrassCurve F) [W.IsElliptic] {d : ℕ} (hd : d ≠ 0)
def meanSquare (hd : d ≠ 0) (v : pointSelmerN F W d → ℝ) : ℝ :=
  letI : Finite (pointSelmerN F W d) := finite_pointSelmerN F W hd
  letI := Fintype.ofFinite (pointSelmerN F W d)
  (∑ s, v s ^ 2) / (Nat.card (pointSelmerN F W d) : ℝ)

/-- Distribution of the squared normalized residues if each soluble class
has square A and every insoluble class has zero residue. -/
theorem meanSquare_residue (v : pointSelmerN F W d → ℝ) (A : ℝ)
    (hv : ∀ s, v s ^ 2 = if selmerProjection F W d hd s = 0 then A else 0) :
    meanSquare F W hd v * Nat.card (pointShaN F W d) = A := by
  let : Finite (pointSelmerN F W d) := finite_pointSelmerN F W hd
  let := Fintype.ofFinite (pointSelmerN F W d)
  let p := selmerProjection F W d hd
  have h : Nat.card p.ker * Nat.card (pointShaN F W d) = Nat.card (pointSelmerN F W d) := by
    have h' := AddSubgroup.card_mul_index p.ker
    have hp : Function.Surjective p := (pointSelmer_shortExact F W d hd).2.2
    rwa [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hp, AddSubgroup.card_top] at h'
  have hh : (∑ s, v s ^ 2) = Nat.card p.ker * A := by
    simp_rw [hv]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [← Fintype.card_subtype]
    exact Nat.card_eq_fintype_card.symm
  unfold meanSquare
  rw [hh]
  have hn : (Nat.card (pointSelmerN F W d) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨⟨0, zero_mem _⟩⟩, by assumption⟩)
  rw [div_mul_eq_mul_div, div_eq_iff hn, ← h, Nat.cast_mul]
  ring

theorem bsd_iff_unitMass (v : pointSelmerN F W d → ℝ) (A L vol : ℝ)
    (hv : ∀ s, v s ^ 2 = if selmerProjection F W d hd s = 0 then A else 0) :
    L * meanSquare F W hd v = vol ↔ L * A = vol * Nat.card (pointShaN F W d) := by
  have : Finite (pointShaN F W d) := finite_pointShaN F W hd
  have hn : (Nat.card (pointShaN F W d) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨⟨0, zero_mem _⟩⟩, by assumption⟩)
  rw [← meanSquare_residue F W hd v A hv, ← mul_assoc, mul_left_inj' hn]

end Projection.SelmerResidue
