module

public import TruthMines.LacunarySeries.Pure

/-!
# Avoiding logarithmic resonances

A gain of one polynomial degree balances a loss of log size
`log t` in the power. The condition below excludes exactly these
comparisons up to bounded error. It acts only within a power class
and only up to the degree available at the larger log size.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real Polynomial
open scoped Classical Topology

variable {ι : Type} {z : ι → ℂ} {u : ι → ℕ → ℕ} {D : ι → ℕ}

/-- The log size of a power, measured positively in the open unit disk. -/
def sizeAt (z : ℂ) (u : ℕ → ℕ) (k : ℕ) : ℝ := logRate z * u k

/-- Within each class of points with a common power, avoid bounded
neighbourhoods of integral logarithmic shifts of orders up to `D i`.
The requirement for `D i = 0` is empty. -/
def Spacing (z : ι → ℂ) (u : ι → ℕ → ℕ) (D : ι → ℕ) : Prop :=
  ∀ i j, SameRay (z i) (z j) → ∀ d : ℕ, 0 < d → d ≤ D i →
    ∀ C : ℝ, ∀ᶠ k in atTop, ∀ l,
      C ≤ |sizeAt (z i) (u i) k - sizeAt (z j) (u j) l - d * log (sizeAt (z i) (u i) k)|

theorem Spacing.comp {κ : Type} (h : Spacing z u D) (f : κ → ι) :
    Spacing (z ∘ f) (u ∘ f) (D ∘ f) :=
  fun i j => h (f i) (f j)

variable {s : Scale} {r : ℝ}

/-- The comparison needed at a single label. -/
def Separated (s : Scale) (b : ℝ) (e f : ℕ → ℕ) (D : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ D →
    Tendsto (fun n => |b * e n - b * f n - d * log (s.t n)|) s.along atTop

theorem Spacing.separated {ρ : ℝ} (h : Spacing z u D) (i j : ι)
    (hi : r ∈ profile (u i) s)
    (hij : z i = z j) (hb : 0 < logRate (z i)) (hu : Hadamard (u i) ρ) :
    Separated s (logRate (z i)) (exponent (u i) s r) (exponent (u j) s r) (D i) := by
  intro d hd hD
  let b := logRate (z i)
  let x (n : ℕ) : ℝ := b * exponent (u i) s r n
  let y (n : ℕ) : ℝ := b * exponent (u j) s r n
  have hp : 0 < b * r := mul_pos hb hi.1
  have hl : Tendsto (fun n => (d : ℝ) * log (x n / s.t n)) s.along (𝓝 (d * log (b*r))) := by
    refine Tendsto.const_mul _ (Tendsto.log ?_ hp.ne')
    simpa only [x,mul_div_assoc] using (normalized hi).const_mul b
  let A := |(d : ℝ) * log (b*r)| + 1
  have ht := hl.abs.eventually_lt_const (show |(d : ℝ) * log (b*r)| < A by unfold A; linarith)
  refine tendsto_atTop.mpr fun C => ?_
  have h' := (hu.index_grows hi).eventually
    (h i j ⟨1,1,one_pos,one_pos,by rw [hij]⟩ d hd hD (C+A))
  filter_upwards [h',ht,s.positive] with n hn hn' hn''
  specialize hn (index (u j) s r n)
  unfold sizeAt at hn
  rw [← hij] at hn
  change C + A ≤ |x n - y n - d * log (x n)| at hn
  change C ≤ |x n - y n - d * log (s.t n)|
  have hx : 0 < x n := mul_pos hb (Nat.cast_pos.mpr (hu.pos _))
  have he : x n - y n - d * log (x n) =
      (x n - y n - d * log (s.t n)) - d * log (x n / s.t n) := by
    rw [log_div hx.ne' hn''.ne']
    ring
  rw [he] at hn
  linarith [hn.trans (abs_sub _ _)]

end TruthMines.LacunarySeries.Resonance
