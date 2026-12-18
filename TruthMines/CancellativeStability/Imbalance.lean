module

public import TruthMines.CancellativeStability.Upper
public import TruthMines.CancellativeStability.Inner
public import TruthMines.CancellativeStability.Curvature

/-!
# Optimal order of the loss for unbalanced cancellative pairs

For each small fixed d>0, require the two rates in nats to
differ by at least d. The sum falls below ln(9/4) by at least
d²/8 at every block length. A loss of 3d²/4 suffices at every
large enough block length.

This concerns arbitrary pairs of families, without assumptions
on uniformity or on the distribution of sizes of their members.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Stability

open Finset Real Filter
open scoped Classical
open TruthMines.Sandglass

variable {d : ℝ} {n : ℕ} {F G : Family (Fin n)}

private theorem upper_loss (hd : 0 < d) (hu : d ≤ 1/25)
    (hf : F.Nonempty) (hg : G.Nonempty) (hf' : Decodes F G) (hg' : Decodes G F)
    (he : n*d ≤ log F.card - log G.card) :
    log F.card + log G.card ≤ n*(2*log (3/2)-d^2/8) := by
  have hh := upper (s := d/4) (by linarith) (by linarith) hf hg hf' hg'
  rw [Fintype.card_fin] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left he hd.le]

private theorem lower_loss (hd : 0 < d) (hu : d ≤ 1/25) :
    ∀ᶠ n : ℕ in atTop, ∃ F G : Family (Fin n), F.Nonempty ∧ G.Nonempty ∧
      Decodes F G ∧ Decodes G F ∧ n*d ≤ log F.card - log G.card ∧
      n*(2*log (3/2)-3*d^2/4) ≤ log F.card + log G.card := by
  let p := 1/3+3*d/8
  let q := 1/3-3*d/8
  let r := log (3/2)+3*d/4*log 2-3*d^2/8
  let u := log (3/2)-3*d/4*log 2-3*d^2/8
  have hp : 0.30 ≤ p ∧ p ≤ 0.35 := by unfold p; constructor <;> linarith
  have hq : 0.30 ≤ q ∧ q ≤ 0.35 := by unfold q; constructor <;> linarith
  have hr : r < binEntropy p-q*log 2 := by
    have hh := lower_tangent hp.1 hp.2
    unfold r p q
    unfold p at hh
    linarith only [hh,sq_pos_of_pos hd]
  have hv : u < binEntropy q-p*log 2 := by
    have hh := lower_tangent hq.1 hq.2
    unfold u p q
    unfold q at hh
    linarith only [hh,sq_pos_of_pos hd]
  have hx : 2*log (3/2)+d ≤ 2*r := by
    unfold r
    linarith only [hd,mul_le_mul_of_nonneg_left low_two hd.le,
      mul_le_mul_of_nonneg_left hu hd.le]
  have hy : 2*log (3/2)-3*d^2/4 = r+u := by unfold r u; ring
  filter_upwards [inner (by linarith [hp.1]) (by linarith [hp.2])
    (by linarith [hq.1]) (by linarith [hq.2]) hr hv] with n hh
  obtain ⟨F,G,hf,hg,hf',hg',h₁,h₂⟩ := hh
  refine ⟨F,G,hf,hg,hf',hg',?_,?_⟩
  · have hs := upper le_rfl (by norm_num) hf hg hf' hg'
    rw [Fintype.card_fin] at hs
    linarith only [hs,h₁,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) n)]
  rw [hy,mul_add]
  exact add_le_add h₁ h₂

/-- Sharp order of the cost of an imbalance of at least d nats per coordinate.
The converse holds at every length and the examples exist at every sufficiently
large length. -/
theorem quadratic_imbalance (hd : 0 < d) (hu : d ≤ 1/25) :
    (∀ (n : ℕ) (F G : Family (Fin n)), F.Nonempty → G.Nonempty →
      Decodes F G → Decodes G F → n*d ≤ |log F.card - log G.card| →
      log F.card + log G.card ≤ n*(2*log (3/2)-d^2/8)) ∧
    ∀ᶠ n : ℕ in atTop, ∃ F G : Family (Fin n), F.Nonempty ∧ G.Nonempty ∧
      Decodes F G ∧ Decodes G F ∧ n*d ≤ log F.card - log G.card ∧
      n*(2*log (3/2)-3*d^2/4) ≤ log F.card + log G.card := by
  refine ⟨?_,lower_loss hd hu⟩
  intro n F G hf hg hf' hg' he
  rcases le_abs.mp he with h|h
  · exact upper_loss hd hu hf hg hf' hg' h
  rw [add_comm]
  exact upper_loss hd hu hg hf hg' hf' (by linarith)


end TruthMines.Cancellative.Stability
