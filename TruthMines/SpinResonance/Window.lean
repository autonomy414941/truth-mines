module

public import TruthMines.SpinResonance.Well

@[expose] public noncomputable section

namespace TruthMines.SpinResonance

/-- Entries in the middle, left buffer, right buffer and at the first well. -/
abbrev Background (n : ℕ) :=
  (Fin n → ℝ) × (Fin (buffer n) → ℝ) × (Fin (buffer n) → ℝ) × ℝ

/-- The second well is the only field tuned to the other variables. -/
abbrev Fields (n : ℕ) := Background n × ℝ

def extend {n : ℕ} (a : Fin n → ℝ) (i : ℕ) := if h : i < n then a ⟨i,h⟩ else 0

@[simp] theorem extend_val {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : extend a i.val = a i := by
  simp [extend, i.isLt]

variable {n : ℕ}

def leftLevel (f : Background n) (E : ℝ) :=
  target (extend f.1) (extend f.2.1) n E

def rightLevel (f : Background n) (E : ℝ) :=
  target (backward (extend f.1) n) (extend f.2.2.1) n E

/-- A local event. Values beyond both buffers are free. -/
structure Resonance (W : ℝ) (f : Fields n) : Prop where
  middle : ∀ i, 256 ≤ f.1.1 i ∧ f.1.1 i ≤ W
  left : ∀ i, W/2 ≤ f.1.2.1 i
  right : ∀ i, W/2 ≤ f.1.2.2.1 i
  tune : ∃ E ∈ Set.Icc (-2 : ℝ) 2, f.1.2.2.2 = leftLevel f.1 E ∧
    |f.2 - rightLevel f.1 E| ≤ coupling (extend f.1.1) n / 128

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The two outward paths start at the corresponding endpoints of the
middle path. All three are expressed in the same ambient space. -/
structure Window (H : F →ₗ[ℝ] F) (f : Fields n) (x l r : ℕ → F) : Prop where
  middle : Segment H x (extend f.1.1) n
  left : Segment H l (extend f.1.2.1) (buffer n)
  right : Segment H r (extend f.1.2.2.1) (buffer n)
  first : l 0 = x 0
  last : r 0 = x (n+1)
  action₁ : H (x 0) = f.1.2.2.2 • x 0 - x 1 - l 1
  action₂ : H (x (n+1)) = f.2 • x (n+1) - x n - r 1

variable {H : F →ₗ[ℝ] F} {f : Fields n} {x l r : ℕ → F} {W : ℝ}

theorem Resonance.pair (h : Resonance W f) (hW : 512 ≤ W) (S : Window H f x l r) :
    ∃ E u v, Transport H E (x 0) (x (n+1)) u ∧ Transport H E (x (n+1)) (x 0) v := by
  let a := extend f.1.1
  have ha : ∀ i < n, 256 ≤ a i ∧ a i ≤ W := by
    intro i hi
    simpa [a, extend, hi] using h.middle ⟨i,hi⟩
  have hb : ∀ i < n, 256 ≤ backward a n i ∧ backward a n i ≤ W :=
    fun i hi => ha _ (by omega)
  have hl : ∀ i < buffer n, W/2 ≤ extend f.1.2.1 i := by
    intro i hi
    simpa [extend, hi] using h.left ⟨i,hi⟩
  have hr : ∀ i < buffer n, W/2 ≤ extend f.1.2.2.1 i := by
    intro i hi
    simpa [extend, hi] using h.right ⟨i,hi⟩
  obtain ⟨E,hE,hD,hD'⟩ := h.tune
  have hp : 0 < W := by linarith
  have hc : 0 ≤ coupling a n := le_trans (by positivity) (coupling_bounds hW ha).1
  obtain ⟨u,hu⟩ := well_transport hW hE ha hl S.middle S.left S.first S.action₁
    (by change |f.1.2.2.2 - leftLevel f.1 E| ≤ coupling a n / 128
        rw [hD, sub_self, abs_zero]
        positivity)
  have hz : reversePath x n 0 = x (n+1) := by simp [reversePath]
  have ho : reversePath x n 1 = x n := by simp [reversePath]
  obtain ⟨v,hv⟩ := well_transport hW hE hb hr S.middle.reverse S.right
    (by rw [hz, S.last]) (D := f.2) (by rw [hz, ho, S.action₂])
    (by rw [coupling_backward]; exact hD')
  exact ⟨E,u,v,hu, by simpa [reversePath] using hv⟩

theorem Resonance.no_separation (h : Resonance W f) (hW : 512 ≤ W)
    (S : Window H f x l r) (P : Probe H)
    (h₁ : 1/4 ≤ P.B (x 0) (x 0)) (h₂ : P.B (x (n+1)) (x (n+1)) ≤ -(1/4)) : False := by
  obtain ⟨E,u,v,hu,hv⟩ := h.pair hW S
  exact P.no_separation (S.middle.size 0 (by omega)) (S.middle.size _ le_rfl) hu hv h₁ h₂

end TruthMines.SpinResonance
