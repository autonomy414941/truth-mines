module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DirectedSlabTrace

/-!
# Power traces of a directed step on a Hilbert space

The block representation uses a real scalar and its orthogonal
complement. Powers are computed by iteration, with no trace on the
first power assumed. The two diagonal sums after a shear have exactly
opposite contributions from the upper right block.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DirectedSlab

open scoped InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Block

variable (K : Block E)

def step (p : ℝ × E) : ℝ × E :=
  (K.p * p.1 + K.u p.2, p.1 • K.v + K.D p.2)

/-- Sum of the power diagonal in the original splitting. -/
def Cycle (b : HilbertBasis ι ℝ E) (n : ℕ) (Z : ℝ) : Prop :=
  HasSum (fun i => ⟪b i, (K.step^[n] (0,b i)).2⟫_ℝ) (Z - (K.step^[n] (1,0)).1)

theorem step_shear (x : E) (hx : K.v + K.D x = K.eigen x • x) (t : ℝ) (y : E) :
    K.step (t,y+t • x) =
      (K.eigen x*t + K.u y, K.rest x y + (K.eigen x*t + K.u y) • x) := by
  apply Prod.ext
  · simp only [step,eigen,map_add,map_smul,smul_eq_mul]
    ring
  · simp only [step,rest_apply,map_add,map_smul,add_smul]
    rw [mul_comm (K.eigen x), mul_smul, ← hx, smul_add]
    abel

theorem power_shear (x : E) (hx : K.v + K.D x = K.eigen x • x) (n : ℕ) :
    ∃ l : E →L[ℝ] ℝ, ∀ t : ℝ, ∀ y : E, K.step^[n] (t,y+t • x) =
      (K.eigen x^n*t + l y, (K.rest x^n) y + (K.eigen x^n*t + l y) • x) := by
  induction n with
  | zero => exact ⟨0, fun t y => by simp⟩
  | succ n ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨K.eigen x • l + K.u.comp (K.rest x^n), fun t y => ?_⟩
    rw [Function.iterate_succ_apply', hl, K.step_shear x hx]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, pow_succ', mul_add, mul_assoc, add_assoc]
    rfl

theorem cycle_bound {x : E} (hx : K.v + K.D x = K.eigen x • x)
    {b : HilbertBasis ι ℝ E} {n : ℕ} {Z L : ℝ}
    (hc : K.Cycle b n Z) (hm : Moment b (K.rest x) n L) :
    |Z - K.eigen x^n| ≤ L^n := by
  obtain ⟨l,hl⟩ := K.power_shear x hx n
  obtain ⟨t,ht,ht'⟩ := hm
  have h₀ : (K.step^[n] (1,0)).1 = K.eigen x^n - l x := by
    simpa [sub_eq_add_neg] using congrArg Prod.fst (hl 1 (-x))
  have h₁ (i : ι) : (K.step^[n] (0,b i)).2 = (K.rest x^n) (b i) + l (b i) • x := by
    simpa using congrArg Prod.snd (hl 0 (b i))
  unfold Cycle at hc
  rw [h₀] at hc
  simp only [h₁, inner_add_right] at hc
  have he := hc.unique (ht.add (sum_rank b l x))
  rwa [show Z - K.eigen x^n = t by linarith only [he]]

end Block

variable {K : Block E} {a N e α d q : ℝ}

/-- One choice of eigenvector works for all powers for which the
complementary traces and the full cyclic masses have been controlled. -/
theorem Budget.cycles [CompleteSpace E] (h : Budget K a N e α d)
    (hq : 0 ≤ q) (ha : N ≤ q*a) (hs : (1+q^2)*e^2 ≤ (q*a-N)^2) :
    ∃ l : ℝ, 0 < l ∧ ∀ (b : HilbertBasis ι ℝ E) (n : ℕ) (Z : ℝ),
      K.Cycle b n Z → Moment b K.D n (N+d) → |Z-l^n| ≤ (q*l)^n := by
  obtain ⟨x,hx,hz,hr⟩ := h.isolate hq ha hs
  refine ⟨_,hz,fun b n Z hc hm => ?_⟩
  have h₀ := (norm_nonneg _).trans h.other
  exact (K.cycle_bound hx hc (K.moment_rest x h.other hm)).trans
    (pow_le_pow_left₀ (by positivity) hr n)

end TruthMines.Core.MeasureTheory.GaugeTheory.DirectedSlab
