module

public import TruthMines.CollatzNonDescent.Average

/-!
# Comparing two counts of the same collisions

Partition the inputs by their last word C. Pair all elements of each part.
The average distance estimate controls their mass from below. For an upper
bound, partition these same pairs by their two first words A, then apply
the coupled binary tree bound to the middle words B.

This avoids the distance cutoff in the two-window method. No regularity
of the sizes of the parts, or independence of the words, is assumed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.CollatzNonDescent

open Finset Real
open scoped Classical

variable {α β γ : Type} {b : ℕ}

def part (S : Finset α) (C : α → γ) (c : γ) : Finset α :=
  S.filter fun x ↦ C x = c

@[simp] theorem mem_part {S : Finset α} {C : α → γ} {c : γ} {x : α} :
    x ∈ part S C c ↔ x ∈ S ∧ C x = c := mem_filter

def edges (S : Finset α) (C : α → γ) : Finset (α × α) :=
  (S ×ˢ S).filter fun z ↦ C z.1 = C z.2

@[simp] theorem mem_edges {S : Finset α} {C : α → γ} {x : α × α} :
    x ∈ edges S C ↔ (x.1 ∈ S ∧ x.2 ∈ S) ∧ C x.1 = C x.2 := by
  simp [edges]

def block (S : Finset α) (A : α → β) (C : α → γ) (a : β × β) :=
  part (edges S C) (fun z ↦ (A z.1,A z.2)) a

/-- Linear minorant of the mass in a single fiber. Its point of
tangency is the mean fiber size. -/
private theorem tangent (x H l : ℝ) (hx : 0 ≤ x) (hl : 0 ≤ l) :
    (2+l)*x*exp H - (1+l)*(exp H)^2 ≤ x^2 * (1+l*(log x-H)) := by
  rcases hx.eq_or_lt with he|hx
  · rw [← he]
    nlinarith [mul_nonneg hl (sq_nonneg (exp H))]
  have hh := add_one_le_exp (H - log x)
  rw [exp_sub,exp_log hx,le_div_iff₀ hx] at hh
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hl hx.le),
    mul_nonneg (show 0 ≤ 1+l by positivity) (sq_nonneg (x - exp H))]

private theorem lower_part (F : Finset α) (B : α → Word b)
    {d w l : ℝ} (t : CoupledTilt d w l) (j : ℕ) (M H Q : ℝ)
    (hq : Q = w*j - d*b + l*(H-M+(1/2-log 2)*b))
    (hB : ∀ x ∈ F, ones (B x) = j)
    (hm : ∀ u, ((F.filter fun x ↦ B x = u).card : ℝ) ≤ exp M) :
    ((2+l)*F.card*exp H - (1+l)*(exp H)^2) * exp Q ≤
      ∑ z ∈ F ×ˢ F, exp (pairCost d w l (B z.1) (B z.2)) := by
  have ha := average_gap F B M hm
  let f (z : α × α) := pairCost d w l (B z.1) (B z.2)
  have he : ∑ z ∈ F ×ˢ F, f z =
      (F.card : ℝ)^2 * (w*j - d*b) + l*(∑ x ∈ F, ∑ y ∈ F, gap (B x) (B y)) := by
    have hh : ∑ z ∈ F ×ˢ F, f z =
        ∑ z ∈ F ×ˢ F, (w*j - d*b + l*gap (B z.1) (B z.2)) := by
      refine sum_congr rfl fun z hz ↦ ?_
      unfold f pairCost
      rw [hB _ (mem_product.mp hz).1,hB _ (mem_product.mp hz).2]
      ring
    rw [hh,sum_add_distrib,sum_const,card_product,nsmul_eq_mul,← mul_sum,sum_product]
    push_cast
    ring
  calc
    _ ≤ (∑ z ∈ F ×ˢ F, (f z - Q + 1)) * exp Q := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      rw [sum_add_distrib,sum_sub_distrib,he,sum_const,sum_const,card_product,
        nsmul_eq_mul,nsmul_eq_mul,hq]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left ha t.bonus,
        tangent F.card H l (by positivity) t.bonus]
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun z _ ↦ ?_
      refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans_eq ?_
      rw [← exp_add,sub_add_cancel]

private theorem lower_edges (S : Finset α) (B : α → Word b) (C : α → γ)
    {d w l : ℝ} (t : CoupledTilt d w l) (j : ℕ) (M : ℝ) (hs : S.Nonempty)
    (hB : ∀ x ∈ S, ones (B x) = j)
    (hm : ∀ c u, (((part S C c).filter fun x ↦ B x = u).card : ℝ) ≤ exp M) :
    exp (2*log S.card - log (S.image C).card + w*j - d*b +
      l*(log S.card - log (S.image C).card - M + (1/2-log 2)*b)) ≤
      ∑ z ∈ edges S C, exp (pairCost d w l (B z.1) (B z.2)) := by
  let D := S.image C
  let H := log S.card - log D.card
  let Q := w*j - d*b + l*(H-M+(1/2-log 2)*b)
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hd : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hs.image C))
  have hav : D.card * exp H = S.card := by
    rw [show H = _ - _ from rfl,exp_sub,exp_log hn,exp_log hd,mul_div_cancel₀ _ hd.ne']
  have hsum : ∑ c ∈ D, ((part S C c).card : ℝ) = S.card := by
    norm_cast
    exact (card_eq_sum_card_fiberwise (f := C) (s := S) (t := D)
      (fun x hx ↦ mem_image_of_mem C hx)).symm
  have he : ∀ z ∈ edges S C, C z.1 ∈ D := fun z hz ↦ mem_image_of_mem C (mem_edges.mp hz).1.1
  rw [← sum_fiberwise_of_maps_to he]
  calc
    _ = ∑ c ∈ D, (((2+l)*(part S C c).card*exp H - (1+l)*(exp H)^2)*exp Q) := by
      rw [← sum_mul,sum_sub_distrib,← sum_mul,← mul_sum,hsum,sum_const,nsmul_eq_mul]
      rw [show 2*log S.card - log (S.image C).card + w*j - d*b +
        l*(log S.card - log (S.image C).card - M + (1/2-log 2)*b) =
        log S.card + H + Q by unfold Q H D; ring,exp_add,exp_add,exp_log hn]
      rw [← hav]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun c _ ↦ ?_
      have hc : (edges S C).filter (fun z ↦ C z.1 = c) = part S C c ×ˢ part S C c := by
        ext z
        simp only [mem_filter,mem_edges,mem_product,mem_part]
        grind
      rw [hc]
      exact lower_part (part S C c) B t j M H Q rfl
        (fun x hx ↦ hB x (mem_part.mp hx).1) (hm c)

/-- A bound for the logarithm of the number of inputs. -/
theorem comparison (S : Finset α) (A : α → β) (B : α → Word b) (C : α → γ)
    {d w l : ℝ} (t : CoupledTilt d w l) (j : ℕ) (M : ℝ) (hs : S.Nonempty)
    (hB : ∀ x ∈ S, ones (B x) = j)
    (hm : ∀ c u, (((part S C c).filter fun x ↦ B x = u).card : ℝ) ≤ exp M)
    (hi : ∀ a, Set.InjOn (fun z : α × α ↦ B z.1) (block S A C a))
    (hp : ∀ a, Paired (block S A C a) (fun z ↦ B z.1) (fun z ↦ B z.2)) :
    (2+l)*log S.card ≤ 2*log (S.image A).card + (1+l)*log (S.image C).card +
      d*b - w*j + l*(M+(log 2-1/2)*b) := by
  have hv := lower_edges S B C t j M hs hB hm
  have hu : ∀ z ∈ edges S C, (A z.1,A z.2) ∈ (S.image A) ×ˢ (S.image A) := by
    intro z hz
    obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_edges.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem A h₁, mem_image_of_mem A h₂⟩
  rw [← sum_fiberwise_of_maps_to hu] at hv
  have ht := hv.trans (sum_le_sum (g := fun _ ↦ (1:ℝ)) (by
    intro a _
    have hb : (edges S C).filter (fun z ↦ (A z.1,A z.2) = a) = block S A C a := by
      ext z
      simp only [block,mem_filter,mem_part]
    rw [hb]
    exact paired_sum _ _ _ t (hi a) (hp a)))
  have ha : 0 < ((S.image A).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hs.image A))
  rw [sum_const,card_product,nsmul_eq_mul,mul_one,Nat.cast_mul,← le_log_iff_exp_le
    (mul_pos ha ha),log_mul ha.ne' ha.ne'] at ht
  linarith

end TruthMines.CollatzNonDescent
