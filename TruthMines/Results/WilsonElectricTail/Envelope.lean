module

public import TruthMines.Results.WilsonElectricTail.Basic
public import TruthMines.Results.WilsonElectricTail.Statement.Star

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

/-- Number of Wilson factors retained in an elementary pointwise bound. -/
structure Envelope (b : ℝ) (m : ℕ) (a : ℝ) : Prop where
  low : Real.exp (-2*b*m) ≤ a
  high : a ≤ 1

namespace Envelope

variable {b a c : ℝ} {m k : ℕ}

theorem pos (h : Envelope b m a) : 0 < a := (Real.exp_pos _).trans_le h.low

theorem mul (h : Envelope b m a) (j : Envelope b k c) : Envelope b (m+k) (a*c) := by
  refine ⟨?_, (mul_le_of_le_one_left j.pos.le h.high).trans j.high⟩
  rw [Nat.cast_add, mul_add, Real.exp_add]
  exact mul_le_mul h.low j.low (Real.exp_pos _).le h.pos.le

theorem prod {v : ℕ} {f : Fin v → ℝ} (h : ∀ i, Envelope b k (f i)) :
    Envelope b (v*k) (∏ i, f i) := by
  constructor
  · have e : Real.exp (-2*b*((v*k : ℕ) : ℝ)) =
        ∏ _i : Fin v, Real.exp (-2*b*k) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      push_cast
      congr 1
      ring
    rw [e]
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => (h i).low
  · exact Finset.prod_le_one₀ (fun i _ => (h i).pos.le) (fun i _ => (h i).high)

theorem wilson (hb : 0 ≤ b) (x : G) : Envelope b 1 (W b x) := by
  refine ⟨?_, W_le hb x⟩
  simpa only [Nat.cast_one, mul_one] using W_ge hb x

theorem fans (hb : 0 ≤ b) (s : Fin k → G) (x : G) : Envelope b k (fan b s x) := by
  simpa only [Nat.mul_one, fan] using prod (f := fun i => W b (x*(s i)⁻¹))
    (fun _ => wilson hb _)

variable {X : Type}

theorem spatial (hb : 0 ≤ b) (F : Frame X) (l r : X) (s : Space) :
    Envelope b 20 (sides b F l r s) :=
  prod (f := fun i => fan b (detours (F.side i) l r) (s i)) fun _ => fans hb _ _

theorem outside (hb : 0 ≤ b) (F : Frame X) (l r : X) (s : Space) (t : Ends) :
    Envelope b 30 (outer b F l r s t) :=
  (spatial hb F l r s).mul ((fans hb (detours F.past l r) t.1).mul
    (fans hb (detours F.future l r) t.2))

theorem normal (hb : 0 ≤ b) (F : Frame X) (l r : X) (u : Star) :
    Envelope b 36 (ordinary b F l r u) :=
  ((outside hb F l r u.1 u.2.2).mul (fans hb u.1 u.2.1.1)).mul
    ((wilson hb (u.2.1.1 * u.2.2.1⁻¹)).mul (wilson hb (u.2.1.1 * u.2.2.2⁻¹)))

end Envelope

structure Regular {X : Type} [TopologicalSpace X] (F : Frame X) : Prop where
  side : ∀ i j, Continuous (F.side i j)
  past : ∀ j, Continuous (F.past j)
  future : ∀ j, Continuous (F.future j)

variable {X : Type} [TopologicalSpace X] {F : Frame X}

theorem Regular.normal (h : Regular F) (b : ℝ) :
    Continuous (fun p : (X × X) × Star => ordinary b F p.1.1 p.1.2 p.2) := by
  have hs := h.side
  have hp := h.past
  have hf := h.future
  unfold ordinary outer sides fan detours
  fun_prop

end TruthMines.Results.WilsonElectricTail
