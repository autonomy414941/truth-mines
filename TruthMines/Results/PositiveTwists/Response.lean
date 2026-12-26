module

public import TruthMines.Results.PositiveTwists.Errors

/-! # Uniform bounds for the prime response and its variation -/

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

/-- L may be chosen last. In particular neither restriction here on L
affects the logarithmic slope required of the archimedean part. -/
structure Data (D : Rows ι) (L C B : ℝ) (α v : ι → Nat.Primes → ℂ × ℂ)
    (H : ι → ι → ℂ → ℂ) (r : τ → ι → Nat.Primes → ℂ × ℂ → ℂ → ℂ)
    (M : ℝ) (d : Nat.Primes → ℝ) : Prop where
  modes : D.Modes B α v H
  kernels : D.Kernels C M H
  err : D.Errors (D.radius B) d r
  level : 1 ≤ L
  small : M ≤ L
  limit : (∑' p, d p) * (1 + D.radius B) ≤ L

theorem Data.total (h : D.Data L C B α v H r M d) : (∑' p, d p) ≤ L :=
  (le_mul_of_one_le_right (tsum_nonneg h.err.pos)
    (le_add_of_nonneg_right (zero_le_one.trans (D.radius_ge h.modes.col.pos)))).trans h.limit

private theorem add_bound (D : Rows ι) (hC : 1 ≤ C) {h : ℝ} (hh : 0 ≤ h)
    {x : ℝ} (hx : 0 ≤ x) :
    2 * (3*C*h) * x * D.mass + h * x ≤ D.budget C * x * h := by
  have he := le_mul_of_one_le_left (mul_nonneg hh hx)
    (one_le_mul_of_one_le_of_one_le hC D.mass_ge)
  unfold budget
  linarith only [he, mul_nonneg hh hx]

variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def feedback (D : Rows ι) (H : ι → ι → ℂ → ℂ) (v : ι → Nat.Primes → ℂ × ℂ)
    (r : τ → ι → Nat.Primes → ℂ × ℂ → ℂ → ℂ)
    (t : τ) (f : ι → ℝ → ℂ) (i : ι) (z : ℂ) :=
  D.transform H f i z + D.errorSum r v t f i z

theorem Data.regular (h : D.Data L C B α v H r M d) (t : τ) (hf : D.Boundary f) :
    D.Regular L (D.budget C) (D.feedback H v r t f) := by
  have hv := h.modes.col
  refine ⟨fun i z hz => (h.kernels.holo h.level h.small hf i hz).add
    (h.err.diff hv hf t i z hz), ?_, ?_⟩
  · intro i z hz
    rw [feedback, feedback, map_add, h.err.conjugate hv hf t i z hz,
      h.kernels.conjugate h.level h.small hf i hz]
  · intro i z hz
    have ht := (h.kernels.translated h.level h.small i hz).control hf
    have hs : ‖D.errorSum r v t f i z‖ ≤ ∑' p, d p :=
      bound_series h.err.sum (fun p => h.err.bound hv hf t i p z hz)
    refine (norm_add_le _ _).trans ((add_le_add ht
      (hs.trans (h.total.trans (D.height_ge L i z.im)))).trans ?_)
    have hc := h.kernels.log_coeff
    have hh := D.hpos h.level i z.im
    have he := le_mul_of_one_le_left hh.le
      (one_le_mul_of_one_le_of_one_le hc D.mass_ge)
    unfold budget
    linarith only [he, hh]

theorem Data.vary (h : D.Data L C B α v H r M d)
    (hf : D.Boundary f) (hg : D.Boundary g) (hu : dist t u ≤ ε) (hc : D.Close ε f g) :
    D.Nearby L (D.budget C) ε (D.feedback H v r t f) (D.feedback H v r u g) := by
  intro i z hz
  have hε := dist_nonneg.trans hu
  have ht := (h.kernels.translated h.level h.small i hz).change hf hg hε hc
  have he := (h.err.near h.modes.col hf hg hu hc i z hz).trans
    (mul_le_mul_of_nonneg_right (h.limit.trans (D.height_ge L i z.im)) hε)
  rw [feedback, feedback, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add ht he).trans
    (D.add_bound h.kernels.log_coeff (D.hpos h.level i z.im).le hε))

theorem Data.response (h : D.Data L C B α v H r M d) (t : τ) :
    D.Response L (D.budget C) (D.feedback H v r t) :=
  ⟨fun _ => h.regular t, fun _ _ _ hf hg hε =>
    h.vary hf hg (show dist t t ≤ _ by rwa [dist_self])⟩

end Rows

end TruthMines.Results.PositiveTwists
