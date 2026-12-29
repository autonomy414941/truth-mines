module

public import TruthMines.Results.Sandglass.Projection

/-!
# Comparing to the independent uniform law

Under independent uniform draws the expected log kernel is
log(1+λ) times the expected number of vacant coordinates. Evaluating
the same two scaling factors by conditioning on the mask gives an
upper bound on the total rate including this extra term.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

def Side.price (X : Side I A) := (Law.uniform A).mean (fun a ↦ -log (X.wt a))

private theorem uniform_product (f : A × B → ℝ) :
    (Law.uniform (A × B)).mean f =
      (Law.uniform A).mean (fun a ↦ (Law.uniform B).mean (fun b ↦ f (a,b))) := by
  simp only [Law.mean,Law.uniform,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
    rw [mul_inv]; ring

private theorem log_kernel (x y : Finset I) :
    log (kernel x y) = log (1+odds) * ∑ i, off i x * off i y := by
  rw [kernel,log_pow,card_as_sum,mul_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [hit,off,vacant,hx,hy]

namespace Scaled

variable {X : Side I A} {Y : Side I B} (h : Scaled X Y)

include h in
private theorem independent :
    log (Fintype.card A) + log (Fintype.card B) ≤ X.price + Y.price -
      log (1+odds) * ∑ i, X.marginal i * Y.marginal i := by
  have hh := (Law.uniform (A × B)).gibbs h.joint.w h.joint.nonneg h.joint.total.le
    (fun z _ ↦ h.joint_pos z.1 z.2)
  rw [Law.entropy_uniform,Fintype.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity),
    uniform_product] at hh
  refine hh.trans_eq ?_
  have he (a : A) (b : B) : -log (h.joint.w (a,b)) =
      -log (X.wt a) + -log (Y.wt b) - log (1+odds) * ∑ i, off i (X.set a) * off i (Y.set b) := by
    simp only [joint]
    rw [log_mul (mul_pos (X.pos _) (Y.pos _)).ne' (zero_lt_one.trans_le (kernel_ge odds_pos _ _)).ne',
      log_mul (X.pos _).ne' (Y.pos _).ne',log_kernel]
    ring
  simp only [he,Law.sub,Law.add,Law.const,Law.mul,Law.sum_mean,Law.rmul]
  rfl

private theorem price_eq :
    X.price = h.flip.hidden - h.mask.mean (fun c ↦ log (X.Z c)) := by
  rw [Side.price,← h.given_mean,hidden,h.mask_flip,← Law.sub]
  apply h.mask.congr
  intro c hc
  have hz := (h.part_pos hc).1
  calc
    _ = (X.given c).mean (fun a ↦ -log ((X.given c).w a) - log (X.Z c)) := by
      apply (X.given c).congr
      intro a ha
      have he := X.recover_raw c a
      rw [Side.raw,restrict,ite_eq_left (X.allowed hz ha)] at he
      rw [← he,log_mul hz.ne' ha.ne']
      ring
    _ = _ := by rw [Law.sub,Law.const]; rfl

omit [Nonempty B] in
private theorem mask_entropy :
    h.mask.entropy =
      -(∑ i, h.masked i) * log odds -
      h.mask.mean (fun c ↦ log (X.Z c)) - h.mask.mean (fun c ↦ log (Y.Z c)) := by
  have he : h.mask.entropy = h.mask.mean (fun c ↦
      -(∑ i, hit i c) * log odds - log (X.Z c) - log (Y.Z c)) := by
    apply h.mask.congr
    intro c hc
    obtain ⟨hx,hy⟩ := h.part_pos hc
    change -log (odds^c.card * X.Z c * Y.Z c) = _
    rw [log_mul (mul_pos (pow_pos odds_pos _) hx).ne' hy.ne',
      log_mul (pow_pos odds_pos _).ne' hx.ne',log_pow,card_as_sum]
    ring
  rw [he,Law.sub,Law.sub,Law.rmul,Law.neg,Law.sum_mean]
  rfl

theorem comparison :
    log (Fintype.card A) + log (Fintype.card B) ≤
      h.mask.entropy + h.hidden + h.flip.hidden +
        ∑ i, (h.masked i * log odds - log (1+odds) * (X.marginal i * Y.marginal i)) := by
  have hi := h.independent
  rw [h.price_eq,h.flip.price_eq,h.mask_flip] at hi
  rw [h.mask_entropy,sum_sub_distrib,← sum_mul,← mul_sum]
  linarith only [hi]

end Scaled

end TruthMines.Sandglass
