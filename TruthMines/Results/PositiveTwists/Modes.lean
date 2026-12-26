module

public import TruthMines.Results.PositiveTwists.Drive

/-! # Exact interpolation on the half-plane of absolute convergence -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {C M : ℝ} {H : ι → ι → ℂ → ℂ} {f g : ι → ℝ → ℂ} {ε : ℝ}

open scoped Classical

variable {B : ℝ} {α v : ι → Nat.Primes → ℂ × ℂ}
variable {d : Nat.Primes → ℝ} {r : ι → Nat.Primes → ℂ × ℂ → ℂ → ℂ}

/-- The correlation matrix has an identity residue, even though each
prime contributes a matrix of rank at most two. -/
structure Modes (D : Rows ι) (B : ℝ) (α v : ι → Nat.Primes → ℂ × ℂ)
    (H : ι → ι → ℂ → ℂ) : Prop where
  col : D.Columns B v
  row : ∀ i p, ‖α i p‖ ≤ B
  value : ∀ i j (z : ℂ), 0 < z.re →
    HasSum (fun p => pairing (α i p) (v j p) * kernelFactor p z)
      (H i j z + if i = j then z⁻¹ else 0)

theorem Modes.factored (h : D.Modes B α v H) (i : ι) (z : ℂ) (p : Nat.Primes) :
    D.KernelBound (‖rate p z‖ * (2*B*B))
      (fun j w => pairing (α i p) (v j p) * kernelFactor p (z-w)) := by
  have he : (fun j w => pairing (α i p) (v j p) * kernelFactor p (z-w)) =
      (fun j w => rate p z * (pairing (α i p) (v j p) * wave p w)) := by
    funext j w
    rw [← rate_wave]
    ring
  rw [he]
  apply KernelBound.scale
  exact D.wave_kernel (by have := h.col.pos; positivity) _
    (fun j => pairing_bound (h.row i p) (h.col.bound j p))

variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]


theorem Modes.integrate (h : D.Modes B α v H) (hK : D.Kernels C M H)
    (hL : 1 ≤ L) (hm : M ≤ L) (hf : D.Boundary f)
    {u : ι → ℂ → ℂ} (hu : ∀ i, Window (u i)) (he : edge u = f)
    (i : ι) {z : ℂ} (hz : 1/8 < z.re) :
    HasSum (fun p => pairing (α i p) (D.drive v f p) * rate p z)
      (D.transform H f i z + D.polar (1/8) u i z) := by
  subst f
  have hs : Summable fun p => ‖rate p z‖ * (2*B*B) := by
    simp only [rate_norm]
    exact (lp_pw_sum (show 1 < 7/8+z.re by linarith)).mul_right _
  have ht := hK.translated hL hm i (z := z) (by linarith)
  rw [transform, ← D.principal_layer hu hf i hz, ← layer_add hf ht (D.principal_bound i hz)]
  simp_rw [← h.col.first_order hf]
  apply layer_sum hf hs (h.factored i z)
  intro j w hw
  exact h.value i j _ (by rw [Complex.sub_re]; linarith [le_abs_self w.re])

end Rows

end TruthMines.Results.PositiveTwists
