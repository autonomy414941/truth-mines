module

public import TruthMines.SpinResonance.Coordinates
public import TruthMines.SpinResonance.Distant

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open scoped RealInnerProductSpace
variable {F J : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {H : F →ₗ[ℝ] F}

/-- Interior one-spin-flip columns after subtracting the constant bulk
diagonal. -/
def JacobiAt (H : F →ₗ[ℝ] F) (e : ℤ → F) (ω : ℤ → ℝ) (i : ℤ) :=
  H (e i) = ω i • e i - e (i-1) - e (i+1)

theorem read_window {e : ℤ → F} (he : ∀ i, ‖e i‖ = 1) {ω : ℤ → ℝ}
    {x : ℤ} {n : ℕ}
    (h : ∀ i ∈ Set.Icc (x - buffer n) (x + n + 1 + buffer n), JacobiAt H e ω i) :
    Window H (readWindow n x ω) (fun j => e (x+j)) (fun j => e (x-j))
      (fun j => e (x+n+1+j)) := by
  let f := readWindow n x ω
  refine ⟨⟨fun i _ => (he _).le, ?_⟩, ⟨fun i _ => (he _).le, ?_⟩,
    ⟨fun i _ => (he _).le, ?_⟩, by simp, by simp [add_assoc], ?_, ?_⟩
  · intro j hj
    have hc : extend f.1.1 j = ω (x + (j+1 : ℕ)) := by
      simp [f, extend, readWindow, assemble, offset, hj]
    change H (e (x + (j+1 : ℕ))) = extend f.1.1 j • _ - _ - _
    unfold JacobiAt at h
    rw [hc, h _ (by constructor <;> omega)]
    congr 2 <;> first | omega | congr 1; omega
  · intro j hj
    have hc : extend f.1.2.1 j = ω (x - (j+1 : ℕ)) := by
      simp [f, extend, readWindow, assemble, offset, hj, sub_eq_add_neg]
    change H (e (x - (j+1 : ℕ))) = extend f.1.2.1 j • _ - _ - _
    unfold JacobiAt at h
    rw [hc, h _ (by constructor <;> omega), sub_right_comm]
    congr 2 <;> first | omega | congr 1; omega
  · intro j hj
    have hc : extend f.1.2.2.1 j = ω (x+n+1+(j+1 : ℕ)) := by
      simp [f, extend, readWindow, assemble, offset, hj]
      congr 1
      omega
    change H (e (x+n+1+(j+1 : ℕ))) = extend f.1.2.2.1 j • _ - _ - _
    unfold JacobiAt at h
    rw [hc, h _ (by constructor <;> omega)]
    congr 2 <;> first | omega | congr 1; omega
  · have hh := h x (by constructor <;> omega)
    rw [JacobiAt, sub_right_comm] at hh
    simpa [f, readWindow, assemble, offset] using hh
  · have hh := h (x+n+1) (by constructor <;> omega)
    simpa [JacobiAt, readWindow, assemble, offset, ← add_assoc] using hh

end TruthMines.SpinResonance
