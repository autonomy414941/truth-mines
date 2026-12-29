module

public import TruthMines.Results.Sandglass.Coupling
public import TruthMines.Core.InformationTheory.SubsetEntropy

/-!
# Integrating over masks missing a specified coordinate

At a fixed coordinate, a,b denote conditional absence probabilities.
The measure on masks missing that coordinate has mass less than one.
Adding the coordinate to a mask multiplies its weight by λab. Thus
the integral of 1+λab is one.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

def Side.marginal (X : Side I A) (i : I) := (Law.uniform A).absent X.set i

namespace Scaled

variable {X : Side I A} {Y : Side I B} {t : ℝ} (h : Scaled X Y t)

def slice (i : I) (f : ℝ → ℝ → ℝ) :=
  h.mask.mean (fun c ↦ off i c * f (X.missing c i) (Y.missing c i))

theorem slice_flip (i : I) (f : ℝ → ℝ → ℝ) :
    h.flip.slice i f = h.slice i (fun a b ↦ f b a) := by
  rw [slice,slice,h.mask_flip]

theorem slice_add (i : I) (f g : ℝ → ℝ → ℝ) :
    h.slice i (fun a b ↦ f a b + g a b) = h.slice i f + h.slice i g := by
  simp only [slice,mul_add,Law.add]

theorem slice_sub (i : I) (f g : ℝ → ℝ → ℝ) :
    h.slice i (fun a b ↦ f a b - g a b) = h.slice i f - h.slice i g := by
  simp only [slice,mul_sub,Law.sub]

theorem slice_mul (i : I) (k : ℝ) (f : ℝ → ℝ → ℝ) :
    h.slice i (fun a b ↦ k * f a b) = k * h.slice i f := by
  unfold slice
  rw [← Law.mul]
  exact h.mask.congr fun _ _ ↦ mul_left_comm ..

theorem slice_le {f g : ℝ → ℝ → ℝ} (i : I)
    (hf : ∀ a b, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → f a b ≤ g a b) :
    h.slice i f ≤ h.slice i g := by
  apply h.mask.mono
  exact fun c _ ↦ mul_le_mul_of_nonneg_left (hf _ _
    (X.missing_nonneg ..) (X.missing_le ..) (Y.missing_nonneg ..) (Y.missing_le ..))
    (off_nonneg ..)

theorem slice_of_zero (i : I) (f : ℝ → ℝ → ℝ) (hf : f 1 1 = 0) :
    h.slice i f = h.mask.mean (fun c ↦ f (X.missing c i) (Y.missing c i)) := by
  apply h.mask.congr
  intro c hc
  by_cases hi : i ∈ c
  · rw [X.missing_of_mem (h.part_pos hc).1 hi,Y.missing_of_mem (h.part_pos hc).2 hi,hf,mul_zero]
  · simp [off,hi]

/-- Probability that the coordinate is in the mask. -/
def masked (i : I) := h.mask.mean (fun c ↦ hit i c)

omit [Nonempty B] in
theorem masked_nonneg (i : I) : 0 ≤ h.masked i := h.mask.mean_nonneg fun _ ↦ hit_nonneg ..

omit [Nonempty B] in
theorem masked_le (i : I) : h.masked i ≤ 1 := h.mask.mean_le fun _ _ ↦ hit_le ..

theorem masked_eq (i : I) : h.masked i = h.slice i (fun a b ↦ t * a * b) := by
  unfold masked slice Law.mean
  rw [split_sum i,split_sum i (fun c ↦ h.mask.w c * (off i c * _))]
  apply sum_congr rfl
  intro c hc
  have hi := (mem_filter.mp hc).2
  simp only [hit,off,hi,mem_insert_self,ite_false,ite_true,sub_zero,sub_self,zero_mul,
    mul_zero,one_mul,mul_one,add_zero,zero_add,mask,card_insert_of_notMem hi,pow_succ,
    Side.Z_insert]
  ring

theorem slice_norm (i : I) : h.slice i (fun a b ↦ 1 + t * a * b) = 1 := by
  rw [slice_add,← h.masked_eq]
  simp only [slice,masked,hit,Law.sub,Law.const,mul_one]
  ring

/-- Probability of the bit of the first difference being one. -/
def diff (i : I) := h.slice i (fun a b ↦ (1-a)*b)

theorem diff_eq (i : I) :
    h.diff i = h.joint.mean (fun z ↦ hit i (X.set z.1 \ Y.set z.2)) := by
  rw [diff,h.slice_of_zero _ _ (by norm_num),
    ← h.mixture (fun a b ↦ hit i (X.set a \ Y.set b))]
  apply h.mask.congr
  intro c _
  have he (a : A) (b : B) : hit i (X.set a \ Y.set b) = hit i (X.set a) * off i (Y.set b) := by
    by_cases ha : i ∈ X.set a <;> by_cases hb : i ∈ Y.set b <;> simp [hit,off,ha,hb]
  simp_rw [he,Law.mul]
  rw [Law.rmul,Law.mean_hit]
  rfl

theorem diff_nonneg (i : I) : 0 ≤ h.diff i := by
  rw [diff_eq]
  exact h.joint.mean_nonneg fun _ ↦ hit_nonneg ..

theorem diff_le (i : I) : h.diff i ≤ 1 := by
  rw [diff_eq]
  exact h.joint.mean_le fun _ _ ↦ hit_le ..

theorem first_marginal (i : I) :
    X.marginal i = h.slice i (fun a b ↦ a + t * a * b) := by
  rw [slice_add,← h.masked_eq,Side.marginal,Law.absent,← h.given_mean]
  unfold masked slice
  rw [← Law.add]
  apply h.mask.congr
  intro c hc
  change X.missing c i = off i c * X.missing c i + hit i c
  by_cases hi : i ∈ c
  · rw [X.missing_of_mem (h.part_pos hc).1 hi]
    simp [hit,off,hi]
  · simp [hit,off,hi]

theorem second_marginal (i : I) :
    Y.marginal i = h.slice i (fun a b ↦ b + t * a * b) := by
  rw [h.flip.first_marginal,h.slice_flip]
  unfold slice
  apply h.mask.congr
  intro c _
  ring

theorem imbalance (i : I) : X.marginal i - Y.marginal i = h.flip.diff i - h.diff i := by
  rw [h.first_marginal,h.second_marginal,diff,diff,h.slice_flip,← slice_sub,← slice_sub]
  unfold slice
  apply h.mask.congr
  intro c _
  ring

end Scaled

end TruthMines.Sandglass
