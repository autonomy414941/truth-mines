module

public import TruthMines.Results.PositiveTwists.Response

/-! # The fixed point is Lipschitz in the free Euler parameter -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {C M : ℝ} {H : ι → ι → ℂ → ℂ} {f g : ι → ℝ → ℂ} {ε : ℝ}

variable {τ : Type} [PseudoMetricSpace τ] {t u : τ} {R : ℝ}
variable {B : ℝ} {α v : ι → Nat.Primes → ℂ × ℂ}
variable {d : Nat.Primes → ℝ} {r : τ → ι → Nat.Primes → ℂ × ℂ → ℂ → ℂ}

theorem Close.mono (h : D.Close ε f g) {δ : ℝ} (hd : ε ≤ δ) : D.Close δ f g :=
  fun i x => (h i x).trans (mul_le_mul_of_nonneg_right hd (D.dpos i x).le)

theorem Boundary.tighten (hf : D.Boundary f) (hg : D.Boundary g) (hR : 0 ≤ R)
    (h : ∀ ε, R ≤ ε → D.Close ε f g → D.Close (ε/2) f g) :
    D.Close R f g := by
  let δ (n : ℕ) := R + 80 * (1/2:ℝ)^n
  have ht : Tendsto δ atTop (𝓝 R) := by
    simpa [δ] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (80:ℝ)).const_add R
  have hm (n : ℕ) : D.Close (δ n) f g := by
    induction n with
    | zero => exact (hf.dist hg).mono (by simp [δ, hR])
    | succ n ih =>
      apply (h _ (le_add_of_nonneg_right (by positivity)) ih).mono
      unfold δ
      rw [pow_succ]
      linarith
  exact fun i x => ge_of_tendsto' (ht.mul_const (D.decay i x)) (fun n => hm n i x)

variable {G : ι → ℂ → ℂ} {a : ℝ} {move : Bool}
variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def SolutionAt (D : Rows ι) (G : ι → ℂ → ℂ) (H : ι → ι → ℂ → ℂ) (v : ι → Nat.Primes → ℂ × ℂ)
    (r : τ → ι → Nat.Primes → ℂ × ℂ → ℂ → ℂ)
    (move : Bool) (a : ℝ) (t : τ) (f : ι → ℝ → ℂ) : Prop :=
  D.Boundary f ∧ edge (D.jump move a (G + D.feedback H v r t f)) = f

theorem Data.solutions (h : D.Data L C B α v H r M d) (hg : D.Arch L (D.budget C) G)
    (move : Bool) (ha : 0 < a) (hu : a ≤ 1/10) :
    ∃ F : τ → ι → ℝ → ℂ, ∀ t, D.SolutionAt G H v r move a t (F t) := by
  apply Classical.axiomOfChoice
  exact fun t => (h.response t).solve h.level (D.budget_ge h.kernels.log_coeff) hg move ha hu

theorem Data.driven (h : D.Data L C B α v H r M d) (hg : D.Arch L (D.budget C) G)
    (t : τ) (hf : D.Boundary f) :
    D.Driven L (D.budget C) (G + D.feedback H v r t f) :=
  (h.regular t hf).driven h.level (D.budget_ge h.kernels.log_coeff) hg

theorem Data.close (h : D.Data L C B α v H r M d) (hG : D.Arch L (D.budget C) G)
    (hf : D.SolutionAt G H v r move a t f) (hg : D.SolutionAt G H v r move a u g) :
    D.Close (dist t u) f g := by
  apply hf.1.tighten hg.1 dist_nonneg
  intro ε he hc
  have h1 := (h.driven hG t hf.1).close (h.driven hG u hg.1)
    (dist_nonneg.trans he) ((h.vary hf.1 hg.1 he hc).add G) move a
  rwa [hf.2, hg.2] at h1

theorem Data.lipschitz (h : D.Data L C B α v H r M d) (hG : D.Arch L (D.budget C) G)
    (hf : D.SolutionAt G H v r move a t f) (hg : D.SolutionAt G H v r move a u g)
    (p : Nat.Primes) :
    ‖D.drive v f p - D.drive v g p‖ ≤ D.radius B * dist t u :=
  h.modes.col.move hf.1 hg.1 dist_nonneg (h.close hG hf hg) p

end Rows

end TruthMines.Results.PositiveTwists
