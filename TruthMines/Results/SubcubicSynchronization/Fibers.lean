module

public import TruthMines.Results.SubcubicSynchronization.Potential

/-!
# Many small fibers with low dispersion

Use a perturbation supported on the slow set. The response is short
enough to retain at least three quarters of its image. At a small
coordinate of the mixture, the perturbation would buy a definite gain
of utility. The budget for that gain and for dispersion, together with
a separate count by mass and fiber size, leaves a quarter of the
original number of states.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.SubcubicSynchronization

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {p : Q → ℝ} {S : Finset Q} {k L : ℕ} {c t ρ : ℝ}

/-- Losing `h` states costs at least `h*n²/k` letters. -/
def Slow (A : Automaton Q α) (k : ℕ) (S : Finset Q) : Prop :=
  ∀ u : List α, Fintype.card Q ^ 2 * (#S - #(A.image S u)) ≤ k * u.length

omit [DecidableEq Q] in
private lemma trim (X : Finset Q) (f : Q → ℝ) (hf : ∀ j, 0 ≤ f j)
    (ht : 0 < t) (h : 4 * (∑ j, f j) ≤ t * #S) :
    4 * #X ≤ 4 * #{j ∈ X | f j < t} + #S := by
  let B := {j ∈ X | ¬ f j < t}
  have hb : (↑(#B) : ℝ) * t ≤ ∑ j, f j := by
    calc
      _ = ∑ _j ∈ B, t := by simp
      _ ≤ ∑ j ∈ B, f j := sum_le_sum fun j hj => le_of_not_gt (mem_filter.mp hj).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hf j
  have hm : 4 * #B ≤ #S := by
    suffices hx : (4 : ℝ) * #B ≤ #S by exact_mod_cast hx
    apply le_of_mul_le_mul_left _ ht
    linarith only [h, hb]
  have he : #{j ∈ X | f j < t} + #B = #X := card_filter_add_card_filter_not _
  omega

lemma sum_fiber_card (A : Automaton Q α) (w : List α) :
    ∑ j, (↑(#(A.preimage {j} w)) : ℝ) = Fintype.card Q := by
  simpa [Automaton.preimage] using
    sum_fiberwise (univ : Finset Q) (fun x => A.eval x w) (fun _ => (1:ℝ))

private lemma Slow.keep (H : Slow A k S) (hk : 0 < k) (hs : Fintype.card Q ≤ k * #S)
    (hprice : c * (Fintype.card Q : ℝ)^2 = 1200 * (k : ℝ)^2)
    (hc : 0 < c) (hc' : c ≤ Fintype.card Q) (w : List α)
    (hw : c * w.length ≤ 200 * Fintype.card Q + 4*c) :
    3 * #S ≤ 4 * #(A.image S w) := by
  have hs' : (Fintype.card Q : ℝ) ≤ k * (#S : ℝ) := by exact_mod_cast hs
  have h : (Fintype.card Q : ℝ)^2 * ↑(#S - #(A.image S w)) ≤
      k * (w.length : ℝ) := by exact_mod_cast H w
  rw [Nat.cast_sub (A.card_image_le S w)] at h
  have hb := mul_le_mul_of_nonneg_left h hc.le
  rw [← mul_assoc, hprice, mul_left_comm c] at hb
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  suffices hh : 3 * (#S : ℝ) ≤ 4 * #(A.image S w) by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hb, mul_le_mul_of_nonneg_left
    (by linarith only [hs', hw, hc'] : c * w.length ≤ 204 * k * (#S : ℝ)) hp.le,
    mul_nonneg (sq_nonneg (k:ℝ)) (Nat.cast_nonneg (α := ℝ) (#S))]

/-- A useful output is reached from `S`. Its load under the mixture stays
away from zero, its fiber is small and its expected tangent gap is tiny. -/
structure Quiet (P : Probe A p L ρ) (k : ℕ) (t : ℝ) (w : List α) (j : Q) : Prop where
  lower : 1 < A.pushMap w P.mix j
  upper : A.pushMap w P.mix j ≤ 1000 * k
  small : #(A.preimage {j} w) ≤ 10 * k
  low : P.dispersion w j ≤ t

private lemma trim_bulk (P : Probe A p L ρ) (hp : ∀ x, 0 ≤ p x) (hk : 0 < k)
    (hs : Fintype.card Q ≤ k * #S) (hm : total p ≤ 101 * Fintype.card Q)
    (w : List α) (X : Finset Q) :
    ∃ J ⊆ X, 4 * #X ≤ 4 * #J + #S ∧ ∀ j ∈ J,
      A.pushMap w P.mix j ≤ 1000 * k ∧ #(A.preimage {j} w) ≤ 10 * k := by
  let f (j : Q) := A.pushMap w P.mix j + 100 * (↑(#(A.preimage {j} w)) : ℝ)
  have hy := A.pushMap_nonneg (P.mix_nonneg hp) w
  have hf (j : Q) : 0 ≤ f j := add_nonneg (hy j) (by positivity)
  have he : ∑ j, f j = total p + 100 * Fintype.card Q := by
    unfold f
    rw [sum_add_distrib, ← Finset.mul_sum, sum_fiber_card]
    change total (A.pushMap w P.mix) + _ = _
    rw [total_push, P.total_mix]
  have hs' : (Fintype.card Q : ℝ) ≤ k * (#S : ℝ) := by exact_mod_cast hs
  have hl : 4 * (∑ j, f j) ≤ 1000 * k * (#S : ℝ) := by
    linarith only [he, hs', hm, Nat.cast_nonneg (α := ℝ) (Fintype.card Q)]
  refine ⟨_, filter_subset _ _, trim X f hf (by positivity) hl, ?_⟩
  intro j hj
  have h := (mem_filter.mp hj).2
  unfold f at h
  constructor
  · linarith only [h, Nat.cast_nonneg (α := ℝ) (#(A.preimage {j} w))]
  · have hh : (↑(#(A.preimage {j} w)) : ℝ) ≤ 10*k := by linarith only [h, hy j]
    exact_mod_cast hh


/-- A perturbation of total mass `2c` on a slow set produces many quiet
fibers. The time horizon for the sampled prefixes can be chosen freely. -/
theorem Slow.quiet_fibers (H : Slow A k S) (hk : 0 < k) (hs : Fintype.card Q ≤ k * #S)
    (hprice : c * (Fintype.card Q : ℝ)^2 = 1200 * (k : ℝ)^2)
    (hc : 0 < c) (hc' : c ≤ Fintype.card Q)
    (ht : 0 < t) (ht' : 6*t ≤ 1) (he : 3*t*#S = c)
    (M : Anchor A c p) (P : Probe A p L ρ) :
    ∃ (w : List α) (J : Finset Q), c * w.length ≤ 200 * Fintype.card Q + 4*c ∧
      #S ≤ 4 * #J ∧ J ⊆ A.image S w ∧ ∀ j ∈ J, Quiet P k t w j := by
  let b (x : Q) : ℝ := if x ∈ S then 6*t else 0
  have hb (x : Q) : 0 ≤ b x := by unfold b; split <;> positivity
  have htotal : total b = 2*c := by
    simp [total, b, sum_ite_mem]
    linarith only [he]
  obtain ⟨w, hw, hbudget⟩ := M.response hc P b hb htotal
  have hkeep := H.keep hk hs hprice hc hc' w hw
  let y := A.pushMap w P.mix
  have hy : ∀ j, 0 ≤ y j := A.pushMap_nonneg (P.mix_nonneg M.nonneg) w
  let f (j : Q) := utility (y j + A.pushMap w b j) - utility (y j) + P.dispersion w j
  have hi (j : Q) := utility_increase (hy j) (A.pushMap_nonneg hb w j)
  have hd := P.dispersion_nonneg M.nonneg w
  have hf (j : Q) : 0 ≤ f j := add_nonneg (sub_nonneg.mpr (hi j)) (hd j)
  have hcost : 4 * (∑ j, f j) ≤ t * #S := by
    change 100 * (∑ j, f j) ≤ 5*c at hbudget
    linarith only [hbudget, he, hc]
  let X := {j ∈ A.image S w | f j < t}
  have hx : 4 * #(A.image S w) ≤ 4 * #X + #S := trim _ f hf ht hcost
  obtain ⟨J, hJ, hJ', hu⟩ := trim_bulk P M.nonneg hk hs
    (by linarith only [M.size, hc']) w X
  refine ⟨w, J, hw, by omega, hJ.trans (filter_subset _ _), ?_⟩
  intro j hj
  obtain ⟨himg, hsmall⟩ := mem_filter.mp (hJ hj)
  unfold f at hsmall
  refine ⟨?_, (hu j hj).1, (hu j hj).2, ?_⟩
  · by_contra! h
    obtain ⟨x, hxs, rfl⟩ := A.mem_image.mp himg
    have hl := A.le_pushMap hb w x
    rw [show b x = 6*t by simp [b, hxs]] at hl
    have hgain := utility_low (hy _) h (by positivity) ht' hl
    linarith only [hsmall, hgain, hd (A.eval x w)]
  · linarith only [hsmall, hi j]

end TruthMines.Results.SubcubicSynchronization
