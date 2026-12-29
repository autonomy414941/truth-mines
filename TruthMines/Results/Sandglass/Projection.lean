module

public import TruthMines.Results.Sandglass.Slices

/-!
# Two independent masks in a recovery argument

For fixed A, the difference A ∖ B tells us the bits of B inside A.
For any second A', the bits of B outside A' determine B. After the
first observation, only the coordinates outside *both* A and A'
need be supplied. Conditional on the vacant mask, two independent
draws of A give a square of the coordinate absence probability.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {I A B : Type} {X : Side I A} {Y : Side I B}

/-- Over all pairs the first difference determines its first argument. -/
def Recovers (X : Side I A) (Y : Side I B) : Prop :=
  ∀ a b a' b', X.set a \ Y.set b = X.set a' \ Y.set b' → a = a'

def cut (X : Side I A) (Y : Side I B) (a : A) (b : B) := X.set a \ Y.set b

variable [Fintype I] [Fintype B]

theorem residual_code (hy : Recovers Y X) (p : Law B) (a a' : A) :
    p.entropy - p.info (cut X Y a) ≤
      ∑ i, off i (X.set a) * off i (X.set a') * binEntropy (p.absent Y.set i) := by
  let s := (X.set a ∪ X.set a')ᶜ
  have hi : Function.Injective (Law.join (cut X Y a) (Law.proj Y.set s)) := by
    intro b b' he
    obtain ⟨hl,hr⟩ := Prod.mk.inj he
    apply hy b a' b' a'
    ext i
    have hh := Finset.ext_iff.mp hl i
    have hk := Finset.ext_iff.mp hr i
    simp only [cut,Law.proj,Finset.mem_sdiff,mem_inter,s,mem_compl,mem_union] at hh hk ⊢
    by_cases i ∈ X.set a <;> by_cases i ∈ X.set a' <;>
      simp_all only [true_and,false_and,not_true_eq_false,not_false_eq_true,and_false,
        or_true,true_or,false_or,and_true,not_iff_not]
  have h := p.subadd (cut X Y a) (Law.proj Y.set s)
  rw [p.info_injective _ hi] at h
  refine ((sub_le_iff_le_add'.mpr h).trans (p.info_project Y.set s)).trans_eq ?_
  have hs : s = univ.filter (fun i ↦ i ∈ s) := by ext; simp
  rw [hs,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases ha : i ∈ X.set a <;> by_cases hb : i ∈ X.set a' <;> simp [s,off,ha,hb]

private theorem direct_code (hy : ∀ a, Function.Injective (fun b ↦ cut Y X b a)) (p : Law B) (a : A) :
    p.entropy ≤ ∑ i, off i (X.set a) * binEntropy (p.absent Y.set i) := by
  let s := (X.set a)ᶜ
  have hi : Function.Injective (Law.proj Y.set s) := by
    intro b b' he
    apply hy a
    ext i
    simpa [Law.proj,s,cut] using Finset.ext_iff.mp he i
  rw [← p.info_injective _ hi]
  refine (p.info_project Y.set s).trans_eq ?_
  have hs : s = univ.filter (fun i ↦ i ∈ s) := by ext; simp
  rw [hs,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases ha : i ∈ X.set a <;> simp [s,off,ha]

variable [Fintype A]

theorem two_draws (hy : Recovers Y X) (p : Law A) (q : Law B) :
    q.entropy - p.mean (fun a ↦ q.info (cut X Y a)) ≤
      ∑ i, (p.absent X.set i)^2 * binEntropy (q.absent Y.set i) := by
  rw [← p.const q.entropy,← p.sub]
  have h (a : A) :
      q.entropy - q.info (cut X Y a) ≤
        ∑ i, off i (X.set a) * p.absent X.set i * binEntropy (q.absent Y.set i) := by
    refine le_trans (p.le_mean (fun a' _ ↦ residual_code hy q a a')) ?_
    rw [p.sum_mean]
    exact sum_le_sum fun i _ ↦ by rw [Law.rmul,Law.mul]; exact le_rfl
  refine (p.mono (fun a _ ↦ h a)).trans_eq ?_
  rw [p.sum_mean]
  exact sum_congr rfl fun i _ ↦ by rw [Law.rmul,Law.rmul,sq]; rfl

namespace Scaled

variable [Nonempty A] [Nonempty B] {t : ℝ} (h : Scaled X Y t)

/-- Conditional entropy of the second family given the vacant mask. -/
def hidden := h.mask.mean (fun c ↦ (Y.given c).entropy)

/-- How much of the second set is revealed by the first difference
when the mask and first set are known. -/
def shown := h.mask.mean (fun c ↦ (X.given c).mean (fun a ↦ (Y.given c).info (cut X Y a)))

theorem direct_injective (hy : ∀ a, Function.Injective (fun b ↦ cut Y X b a)) :
    h.hidden ≤ ∑ i, h.slice i (fun a b ↦ a * binEntropy b) := by
  have h₀ (c : Finset I) : (Y.given c).entropy ≤
      ∑ i, X.missing c i * binEntropy (Y.missing c i) := by
    refine le_trans ((X.given c).le_mean (fun a _ ↦ direct_code hy (Y.given c) a)) ?_
    rw [Law.sum_mean]
    exact sum_le_sum fun i _ ↦ by rw [Law.rmul]; exact le_rfl
  refine (h.mask.mono (fun c _ ↦ h₀ c)).trans_eq ?_
  rw [Law.sum_mean]
  exact sum_congr rfl fun i _ ↦ (h.slice_of_zero i (fun a b ↦ a * binEntropy b) (by simp)).symm

theorem direct (hy : Recovers Y X) :
    h.hidden ≤ ∑ i, h.slice i (fun a b ↦ a * binEntropy b) :=
  h.direct_injective fun a b b' he ↦ hy b a b' a he

theorem residual (hy : Recovers Y X) :
    h.hidden - h.shown ≤ ∑ i, h.slice i (fun a b ↦ a^2 * binEntropy b) := by
  rw [hidden,shown,← Law.sub]
  refine (h.mask.mono (fun c _ ↦ two_draws hy (X.given c) (Y.given c))).trans_eq ?_
  rw [Law.sum_mean]
  exact sum_congr rfl fun i _ ↦ (h.slice_of_zero i (fun a b ↦ a^2 * binEntropy b) (by simp)).symm

end Scaled

end TruthMines.Sandglass
