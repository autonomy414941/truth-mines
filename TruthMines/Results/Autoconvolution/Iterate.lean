module

public import TruthMines.Results.Autoconvolution.Exchange
public import TruthMines.Results.Autoconvolution.Dilation

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

open Finset (range)

variable {u v : ℕ → ℝ → ℝ} {n k : ℕ}

private lemma partial_bound (F : Family f d M n u v) (hk : k ≤ n) (x : ℝ) :
    ∑ i ∈ range k, (u i x + v i x) ≤ f x/2 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    (fun i _ _ => (F.pairs i).ng x)).trans (F.safe x)

private lemma iterate (F : Family f d M n u v) (P : Profile p d M f) (hk : k ≤ n) :
    ∃ g, Good g ∧ (∫ t, g t) = 1 ∧
      (∀ x, |g x - f x| ≤ ∑ i ∈ range k, (u i x + v i x)) ∧
      energy p g ≤ energy p f + ∑ i ∈ range k, balance p M f (u i) (v i) := by
  induction k with
  | zero =>
    exact ⟨f, P.prob.toGood, P.prob.mass, fun _ => by simp, by simp⟩
  | succ k ih =>
    obtain ⟨g, hg, mg, hgf, hg₀⟩ := ih (Nat.le_of_succ_le hk)
    have hbd (x : ℝ) := abs_le.mp ((hgf x).trans (partial_bound F (Nat.le_of_succ_le hk) x))
    have hw (x : ℝ) : u k x + v k x ≤ f x/2 := by
      have hh := partial_bound F hk x
      rw [Finset.sum_range_succ] at hh
      exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg
        (fun i _ => (F.pairs i).ng x))) hh
    have H := F.pairs k
    have e := exchange P H hg (fun x => by linarith [(hbd x).1])
      (fun x => by linarith [(hbd x).2, P.prob.nn x]) hw
    have ig := H.gu.sub H.gv
    have im : (∫ x, u k x - v k x) = 0 := by
      rw [integral_sub H.gu.int H.gv.int, H.equal, sub_self]
    rw [Finset.sum_range_succ]
    by_cases h : energy p (fun x => g x + (u k x - v k x)) ≤
        energy p g + balance p M f (u k) (v k)
    · refine ⟨_, hg.add ig, ?_, ?_, by linarith only [h, hg₀]⟩
      · rw [integral_add hg.int ig.int, mg, im, add_zero]
      intro x
      rw [Finset.sum_range_succ, abs_le]
      constructor <;> linarith only [abs_le.mp (hgf x), H.nu x, H.nv x]
    · refine ⟨_, hg.sub ig, ?_, ?_, by linarith only [e, h, hg₀]⟩
      · rw [integral_sub hg.int ig.int, mg, im, sub_zero]
      intro x
      rw [Finset.sum_range_succ, abs_le]
      constructor <;> linarith only [abs_le.mp (hgf x), H.nu x, H.nv x]

def budget (p : ℝ) := 1 + rate p

/-- After all the exchanges, the resulting density is still supported
in the enlarged interval. Comparing it with the infimum bounds the
combined net saving by the enlargement cost plus the original slack. -/
lemma Family.budget_le (F : Family f d M n u v) (P : Profile p d M f) :
    saving p * M^(p-1) * (∑ i ∈ range n, (∫ x, u i x)^2) ≤
      budget p * d + ∑ i ∈ range n, fee p M f (u i) (v i) := by
  obtain ⟨g, hg, mg, hgf, eg⟩ := iterate F P le_rfl
  have hc (x : ℝ) := abs_le.mp ((hgf x).trans (F.safe x))
  have hg' : Prob g (1+d) := by
    refine ⟨hg, fun x => by linarith [(hc x).1, P.prob.nn x], ?_, mg⟩
    intro x hx
    linarith only [P.prob.supp x hx, hc x]
  unfold balance at eg
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at eg
  unfold budget
  linarith only [support_bound P.hp hg' (by linarith [P.hd]), P.level, eg]

end TruthMines.Results.Autoconvolution
