module

public import TruthMines.Core.Combinatorics.CancellativeFamily
public import TruthMines.Results.CancellativeStability.Local

/-!
# A quadratic bound for unequal message weights

Scale at odds two, as in the sum bound. Keep the entropy and
the two one-way contributions at each coordinate until both
directional weights have been applied.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Stability

open Finset Real Filter
open TruthMines.Core.Combinatorics.CancellativeFamily
open TruthMines.Core.InformationTheory
open scoped Classical
open TruthMines.Sandglass

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {X : Side I A} {Y : Side I B} (h : Scaled X Y 2) {s : ℝ}

private def cost (i : I) := binEntropy (h.masked i) - log 2 * h.masked i + h.slice i oneWay

private theorem side (hx : ∀ b, Function.Injective (fun a ↦ cut X Y a b)) :
    log (Fintype.card A) ≤ ∑ i, cost h i := by
  have he (i : I) : cost h i = binEntropy (h.masked i) +
      h.flip.slice i (fun a b ↦ a*binEntropy b) - h.slice i (fun a b ↦ a*phi (2*b)) := by
    rw [cost]
    rw [h.slice_flip]
    have ht : h.slice i oneWay = h.slice i (fun a b ↦ b*binEntropy a) -
        h.slice i (fun a b ↦ a*phi (2*b)) + log 2 * h.masked i := by
      unfold oneWay
      rw [h.masked_eq,← h.slice_sub,← h.slice_mul,← h.slice_add]
      congr 1
      funext a b
      ring
    rw [ht]
    ring
  simp_rw [he,sum_sub_distrib,sum_add_distrib]
  linarith only [h.mask_identity,h.noise_bound,h.mask_upper,h.flip.direct_injective hx]

private theorem coordinate (hs : 0 ≤ s) (hu : s ≤ 1/25) (i : I) :
    (1+s)*cost h i + (1-s)*cost h.flip i ≤ 2*log (3/2)+2*s^2 := by
  have he : (1+s)*h.slice i oneWay + (1-s)*h.flip.slice i oneWay ≤ 5.95*s^2*h.masked i := by
    rw [h.slice_flip,h.masked_eq,← h.slice_mul,← h.slice_mul,← h.slice_add,← h.slice_mul]
    exact h.slice_le i (fun _ _ ha ha' hb hb' ↦ local_bound hs hu ha ha' hb hb')
  have hf : h.flip.masked i = h.masked i := by rw [Scaled.masked,Scaled.masked,h.mask_flip]
  rw [cost,cost,hf]
  linarith only [he,mask_bound hs hu (h.masked_nonneg i) (h.masked_le i)]

theorem prices (hs : 0 ≤ s) (hu : s ≤ 1/25) (u : A → Finset I) (v : B → Finset I)
    (hx : ∀ b, Function.Injective (fun a ↦ u a \ v b))
    (hy : ∀ a, Function.Injective (fun b ↦ v b \ u a)) :
    (1+s)*log (Fintype.card A) + (1-s)*log (Fintype.card B) ≤
      Fintype.card I * (2*log (3/2)+2*s^2) := by
  obtain ⟨X,Y,h₁,h₂,h⟩ := scale_at 2 (by norm_num) u v
  subst u v
  refine (add_le_add (mul_le_mul_of_nonneg_left (side h hx) (by linarith : 0 ≤ 1+s))
    (mul_le_mul_of_nonneg_left (side h.flip hy) (by linarith : 0 ≤ 1-s))).trans ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact (sum_le_sum (fun i _ ↦ coordinate h hs hu i)).trans_eq (by simp [mul_add])

theorem upper [d : DecidableEq I] {F G : Finset (Finset I)} (hs : 0 ≤ s) (hu : s ≤ 1/25)
    (hf : F.Nonempty) (hg : G.Nonempty) (hd : Decodes F G) (hd' : Decodes G F) :
    (1+s)*log F.card + (1-s)*log G.card ≤ Fintype.card I * (2*log (3/2)+2*s^2) := by
  have hi : d = Classical.typeDecidableEq I := Subsingleton.elim ..
  subst d
  let : Nonempty ↥F := hf.to_subtype
  let : Nonempty ↥G := hg.to_subtype
  have hh := prices hs hu (fun a : ↥F ↦ a.val) (fun b : ↥G ↦ b.val)
    (fun b a c he ↦ Subtype.ext (hd _ a.property _ c.property _ b.property he))
    (fun a b c he ↦ Subtype.ext (hd' _ b.property _ c.property _ a.property he))
  simpa only [Fintype.card_coe] using hh


end TruthMines.Cancellative.Stability
