module

public import TruthMines.Results.BinaryMultiplyingChannel.Statement
public import TruthMines.Results.BinaryMultiplyingChannel.Average

/-!
# Sending side information through a code for uniform inputs

For either receiver, only a short list of symbols is plausible given its
observation. Randomly bin both messages, apply the given fixed-length
protocol, and use each receiver's own list. Averaging fixes the two bin maps
once and for all, even if the original data at the terminals are correlated.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {X Y A B Ω Θ : Type} [Fintype X] [Fintype A] [Nonempty A]

theorem avg_eval [DecidableEq X] (x : X) (f : A → ℝ) :
    avg (fun g : X → A ↦ f (g x)) = avg f := by
  classical
  rw [avg_equiv (Equiv.funSplitAt x A) (fun g ↦ f (g x)) (fun z ↦ f z.1) (fun _ ↦ rfl), avg_prod]
  simp

private theorem collision {x y : X} (h : x ≠ y) :
    avg (fun g : X → A ↦ ind (g x = g y)) = 1 / Fintype.card A := by
  classical
  let z : {i // i ≠ x} := ⟨y, h.symm⟩
  rw [avg_equiv (Equiv.funSplitAt x A) (fun g ↦ ind (g x = g y))
    (fun p ↦ ind (p.1 = p.2 z)) (fun _ ↦ rfl), avg_prod]
  have he : ∀ a : A, avg (fun g : {i // i ≠ x} → A ↦ ind (a = g z)) =
      1 / Fintype.card A := by
    intro a
    refine (avg_eval z (fun b ↦ ind (a = b))).trans ?_
    rw [avg_ind_eq, ← Finset.sum_boole]
    congr 1
    exact Fintype.sum_ite_eq a (fun _ ↦ (1 : ℝ))
  simp_rw [he, avg_const]

open Classical in
private def decode [Nonempty X] (g : X → A) (s : Finset X) (a : A) : X :=
  if h : ∃ x ∈ s, g x = a then h.choose else Classical.arbitrary _

private theorem decode_err [Nonempty X] (x : X) (s : Finset X) :
    avg (fun g : X → A ↦ ind (decode g s (g x) ≠ x)) ≤
    ind (x ∉ s) + (s.card : ℝ) / Fintype.card A := by
  classical
  by_cases hx : x ∈ s
  · have h : ∀ g : X → A, ind (decode g s (g x) ≠ x) ≤
        ∑ y ∈ s.erase x, ind (g x = g y) := by
      intro g
      have ex : ∃ y ∈ s, g y = g x := ⟨x, hx, rfl⟩
      by_cases hg : decode g s (g x) = x
      · rw [ind_false (by exact not_not.mpr hg)]
        exact sum_nonneg fun _ _ ↦ ind_nonneg _
      have hgood : decode g s (g x) ∈ s ∧ g (decode g s (g x)) = g x := by
        simpa [decode, ex] using ex.choose_spec
      apply le_trans _ (single_le_sum (f := fun y ↦ ind (g x = g y))
        (fun _ _ ↦ ind_nonneg _) (mem_erase.mpr ⟨hg, hgood.1⟩))
      exact (ind_le_one _).trans_eq (ind_true hgood.2.symm).symm
    apply (avg_mono h).trans
    rw [Finset.expect_sum_comm _ _ (fun (g : X → A) y ↦ ind (g x = g y))]
    calc
      _ = ∑ _y ∈ s.erase x, 1 / (Fintype.card A : ℝ) :=
        sum_congr rfl fun _ hy ↦ collision (mem_erase.mp hy).1.symm
      _ ≤ ∑ _y ∈ s, 1 / (Fintype.card A : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ ↦ by positivity
      _ = _ := by simp [hx, nsmul_eq_mul, div_eq_mul_inv]
  · rw [ind_true hx]
    apply (avg_mono (fun g : X → A ↦ ind_le_one (decode g s (g x) ≠ x))).trans
    rw [avg_const]
    exact le_add_of_nonneg_right (by positivity)

/-- Average error allowance for a candidate list when the bin alphabet is `A`. -/
def listLoss (A : Type) [Fintype A] [Fintype Ω] (x : Ω → X) (s : Ω → Finset X) : ℝ :=
  avg (fun w ↦ ind (x w ∉ s w) + ((s w).card : ℝ) / Fintype.card A)

variable [Fintype Ω] [Nonempty Ω] [Fintype Θ] [Nonempty Θ] [Nonempty X]
  [Fintype Y] [Nonempty Y] [Fintype B] [Nonempty B]

omit [Nonempty Ω] in
private theorem pick_bins (x : Ω → X) (s : Ω → Finset X) (pen : Ω → A → ℝ) :
    ∃ g : X → A, avg (fun w ↦ ind (decode g (s w) (g (x w)) ≠ x w) + pen w (g (x w))) ≤
      listLoss A x s + avg (fun w ↦ avg (pen w)) := by
  apply (exists_le_avg (fun g : X → A ↦ avg (fun w ↦
    ind (decode g (s w) (g (x w)) ≠ x w) + pen w (g (x w))))).imp
  intro g h
  apply h.trans
  rw [avg_comm, listLoss, ← avg_add]
  apply avg_mono
  intro w
  rw [avg_add _ (fun g : X → A ↦ pen w (g (x w))), avg_eval]
  exact add_le_add_left (decode_err _ _) _

/-- Two independent bin maps reduce simultaneous decoding with side information
to any given code for independent uniform data. -/
theorem bin_talk {k : ℕ} {f : A → B → B} {g : A → B → A} (h : Talk k f g)
    (x : Ω → X) (y : Θ → Y) (s : Ω → Finset X) (t : Θ → Finset Y) :
    ∃ p : X × Finset Y → Finset X × Y → Y, ∃ q : X × Finset Y → Finset X × Y → X,
    Talk k p q ∧
    avg (fun w ↦ avg (fun z ↦ ind (p (x w, t z) (s w, y z) ≠ y z ∨
      q (x w, t z) (s w, y z) ≠ x w))) ≤ listLoss A x s + listLoss B y t + error f g := by
  let e (a : A) (b : B) := ind (f a b ≠ b ∨ g a b ≠ a)
  obtain ⟨u, hu⟩ := pick_bins x s (fun _ a ↦ avg (e a))
  obtain ⟨v, hv⟩ := pick_bins y t (fun _ b ↦ avg (fun w ↦ e (u (x w)) b))
  simp only [avg_const] at hu hv
  rw [avg_comm (fun b w ↦ e (u (x w)) b)] at hv
  refine ⟨_, _, (h.pre (fun a : X × Finset Y ↦ u a.1)
    (fun b : Finset X × Y ↦ v b.2)).post (fun a ↦ decode v a.2) (fun b ↦ decode u b.1),
    ?_⟩
  let a (w : Ω) := ind (decode u (s w) (u (x w)) ≠ x w)
  let b (z : Θ) := ind (decode v (t z) (v (y z)) ≠ y z)
  have he : ∀ w z, ind (decode v (t z) (f (u (x w)) (v (y z))) ≠ y z ∨
      decode u (s w) (g (u (x w)) (v (y z))) ≠ x w) ≤
      a w + (b z + e (u (x w)) (v (y z))) := by
    intro w z
    dsimp [a, b, e]
    by_cases hfg : f (u (x w)) (v (y z)) ≠ v (y z) ∨ g (u (x w)) (v (y z)) ≠ u (x w)
    · rw [ind_true hfg]
      exact (ind_le_one _).trans ((le_add_of_nonneg_left (ind_nonneg _)).trans
        (le_add_of_nonneg_left (ind_nonneg _)))
    rw [ind_false hfg]
    push Not at hfg
    rw [hfg.1, hfg.2]
    unfold ind
    split_ifs <;> norm_num
    tauto
  apply (avg_mono (fun w ↦ avg_mono (he w))).trans
  simp_rw [avg_add (fun _ ↦ a _) (fun z ↦ b z + _), avg_const]
  rw [avg_add, avg_comm (fun w z ↦ b z + e (u (x w)) (v (y z)))]
  simp_rw [avg_add (fun _ ↦ b _) (fun w ↦ e (u (x w)) _), avg_const]
  rw [avg_add] at hu
  change avg a + avg (fun w ↦ avg (e (u (x w)))) ≤ listLoss A x s + error f g at hu
  change avg (fun z ↦ b z + avg (fun w ↦ e (u (x w)) (v (y z)))) ≤ _ at hv
  linarith

end TruthMines.BMC
