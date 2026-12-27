module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonExitEnvelope

/-!
# A compact Wilson gap from a family of terminal tests

The shape and size can depend on the terminal interaction. The
comparison is carried back along the descent on precisely that shape.
Each choice may have its own range threshold and winding constants.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBallBridge

open WilsonSlabExit WilsonShapeTwo

/-- The type S restricts the states to the proposed class, including
any required control of an overshoot. I indexes allowed test shapes. -/
structure Family (S I : Type*) where
  geom : I → Geometry
  valid : ∀ i, (geom i).Valid
  pair : S → I → ℕ → Pair
  C : I → ℝ
  c : I → ℝ
  coeff : ∀ i, 0 ≤ C i
  decay : ∀ i, 0 < c i
  start : I → ℕ
  positive : ∀ i, 0 < start i
  level : S → ℝ
  top : ℝ
  drop : ℝ
  strict : 0 < drop
  D : ℕ
  hd : 2 ≤ D
  depth : I → ℕ
  T : ℕ
  step : ∀ x, top < level x → ∃ y, level y ≤ level x - drop ∧
    ∀ i s, start i ≤ s → ∃ d, 2 ≤ d ∧ d ≤ D ∧
      Match (pair x i (d*s)) (pair y i s) ((geom i).tight (C i) (c i) s)
  terminal : ∀ x, level x ≤ top → ∃ i s, start i ≤ s ∧ (geom i).n*s ≤ T ∧
    (pair x i s).excess + (geom i).envelope (C i) (c i) D (depth i) s ≤ (geom i).limit

namespace Family

variable {S I : Type*} (B : Family S I)

theorem lift (k : ℕ) (x : S) (hk : B.level x ≤ B.top + k*B.drop) :
    ∃ i s, B.start i ≤ s ∧ (B.geom i).n*s ≤ B.D^k * B.T ∧
      (B.pair x i s).excess + (B.geom i).envelope (B.C i) (B.c i) B.D (B.depth i) s ≤ (B.geom i).limit := by
  induction k generalizing x with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_mul, add_zero] at hk
    simpa only [pow_zero, one_mul] using B.terminal x hk
  | succ k ih =>
    by_cases hx : B.level x ≤ B.top
    · obtain ⟨i,s,h1,h2,h3⟩ := B.terminal x hx
      have hd := B.hd
      exact ⟨i, s, h1, h2.trans (Nat.le_mul_of_pos_left _
        (pow_pos (by omega : 0 < B.D) _)), h3⟩
    obtain ⟨y,hy,hs⟩ := B.step x (lt_of_not_ge hx)
    rw [Nat.cast_succ] at hk
    obtain ⟨i,s,h1,h2,h3⟩ := ih y (by linarith only [hy,hk])
    obtain ⟨d,hd,hd',he⟩ := hs i s h1
    refine ⟨i, d*s, h1.trans (Nat.le_mul_of_pos_left s (by omega)), ?_, ?_⟩
    · rw [pow_succ', mul_assoc, mul_left_comm (B.geom i).n d s]
      exact Nat.mul_le_mul hd' h2
    · linarith only [he.transport, h3, (B.geom i).envelope_step (B.coeff i) (B.decay i)
        (B.depth i) hd hd' (s := s)]

/-- A prior comparison can use up to the remaining budget on the
selected shape. Both the number of steps and the entry scale have
explicit bounds for use with a physical spacing. -/
def Entry (N : ℕ) (β : ℝ) (A k : ℕ) : Prop :=
  ∃ x, B.level x ≤ B.top + k*B.drop ∧ ∀ i s, B.start i ≤ s →
    ∃ a, 0 < a ∧ a ≤ A ∧ ∀ [_h : NeZero (a*s)],
      Match ((B.geom i).pair N β (a*s)) (B.pair x i s)
        ((B.geom i).envelope (B.C i) (B.c i) B.D (B.depth i) s)

variable {N A k : ℕ} {β r : ℝ}

theorem choose (h : B.Entry N β A k) :
    ∃ i s, 0 < s ∧ (B.geom i).n*s ≤ A * (B.D^k * B.T) ∧
      ∀ [_h : NeZero s], ((B.geom i).pair N β s).excess ≤ (B.geom i).limit := by
  obtain ⟨x,hk,hx⟩ := h
  obtain ⟨i,s,h1,h2,h3⟩ := B.lift k x hk
  obtain ⟨a,ha,ha',he⟩ := hx i s h1
  refine ⟨i, a*s, Nat.mul_pos ha ((B.positive i).trans_le h1), ?_, ?_⟩
  · rw [mul_left_comm (B.geom i).n a s]
    exact Nat.mul_le_mul ha' h2
  · intro _
    exact he.transport.trans h3

theorem physical_rate (hβ : 0 ≤ β) (h : B.Entry N β A k) (hr : 0 ≤ r)
    (hu : ∀ i, r*↑(A*(B.D^k * B.T)) ≤ (B.geom i).rate)
    (L : ℕ) [NeZero L] (hL : 2*(A*(B.D^k * B.T)) ≤ L) :
    Anchor N hβ L (Real.exp (-r)) := by
  obtain ⟨i,s,hs,ht,hf⟩ := B.choose h
  let : NeZero s := ⟨hs.ne'⟩
  exact B.valid i hβ hf r hr
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hr).trans (hu i)) L
    ((Nat.mul_le_mul_left 2 ht).trans hL)

theorem propagates (hβ : 0 ≤ β) (h : B.Entry N β A k) : Propagates N hβ := by
  obtain ⟨i,s,hs,_,hf⟩ := B.choose h
  let : NeZero s := ⟨hs.ne'⟩
  exact (B.geom i).propagates hβ (B.valid i) hf

theorem compact {K : Set ℝ} (hK : IsCompact K) (hb : ∀ β ∈ K, 0 ≤ β)
    (h : ∀ β ∈ K, ∃ A k, B.Entry N β A k) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℕ, ∀ β, ∀ hβ : β ∈ K, ∀ L : ℕ, [NeZero L] →
      M ≤ L → Anchor N (hb β hβ) L (Real.exp (-r)) := by
  apply compact_rate hK hb
  intro β hβ
  obtain ⟨_,_,he⟩ := h β hβ
  exact B.propagates (hb β hβ) he

end Family

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBallBridge
