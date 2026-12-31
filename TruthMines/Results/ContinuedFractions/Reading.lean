module

public import TruthMines.Results.ContinuedFractions.TableHeight

/-!
# Reading arbitrarily many transitions

The index of the reference word is constant along the ultrafilter
at each step. The extra exponent need not be constant. The same
system handles all finite sets of exponent sequences.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along)

variable [Sampling] {F : IntermediateField ℚ ℂ} {ι : Type} {z : ι → ℕ → ℚ}
    {A : System F z}

private theorem signed {u : ℕ → ℂ} (hu : A.Small u) (P : TraceScale) (h : ℕ → ℕ) :
    A.Small (fun n => ((P.period n).sign (h n) : ℂ) * u n) := by
  rcases (Ultrafilter.eventually_or (f := Sampling.filter)).mp
    (Eventually.of_forall fun n => (P.period n).sign_cases (h n)) with g|g
  · apply hu.congr
    filter_upwards [g] with n hn
    simp [hn]
  · have hn : A.Small (-u) :=
      ⟨Submodule.neg_mem _ hu.bound, fun w => (hu.fits w).neg⟩
    apply hn.congr
    filter_upwards [g] with n he
    simp [he]

variable {d : ℕ → ℤ} {b H : ℕ} (hd : Alphabet d b) [Fintype ι]

theorem Series.read (J : Series d H)
    (ht : ∀ t s, A.Small (complexify (Series.term J t s)))
    (hr : ∀ S, System.Reads F z (A.family S) S (Series.traces hd J))
    {h : ℕ → ℕ} (hh : ∀ᶠ n in along, 2*h n ≤ (J n).run.period.m) (s : Slot) :
    A.Small (fun n => ((J n).mixed (zoom n) (h n) s : ℂ)) := by
  let P := Series.traces hd J
  have h₁ := (signed (ht .first s) P h).times_trace
    (s := fun n => P.length n - 2*h n) hr (Eventually.of_forall fun _ => Nat.sub_le ..)
  have h₂ := (signed (ht .second s) P (fun n => P.length n-h n)).times_trace
    (s := fun n => 2*h n) hr hh
  apply (((ht .fixed s).add h₁).add h₂).congr
  apply Eventually.of_forall
  intro n
  simp only [Jump.mixed_eq, Rat.cast_add, Rat.cast_mul, Pi.add_apply, Pi.mul_apply,
    complexify_apply]
  rfl

variable {T : Type} {x : ℕ → ℝ} (hx : Expansion d x)
    (J : T → Series d H) (a : ℕ → ℕ → ℕ)

private def state (d : ℕ → ℤ) (x : ℕ → ℝ) (a : ℕ → ℕ → ℕ) (i n : ℕ) : ℂ :=
  centered d x (window n) (zoom n) (a n i)

include hx in
private theorem read_path [Fintype T]
    (ha : ∀ᶠ n in along, ∀ i, ∃ t, (J t n).Covers (a n i) (a n (i+1)))
    (ht : ∀ j t s, A.Small (complexify (Series.term (J j) t s)))
    (hr : ∀ S j, System.Reads F z (A.family S) S (Series.traces hd (J j)))
    (w : ℝ) (i : ℕ) : A.Fits w (state d x a i) := by
  apply System.solve
  · intro j
    apply mem_growth
    apply Eventually.of_forall
    intro n
    rw [state, Complex.norm_real, Real.norm_eq_abs, scale_zero]
    exact (TruthMines.ContinuedFractions.Expansion.centered_bound hx) hd (zoom_ge n) (TruthMines.ContinuedFractions.Alphabet.zoom_sq hd ..)
  intro j
  obtain ⟨t, h⟩ := Ultrafilter.eventually_exists_iff.mp (ha.mono fun n hn => hn j)
  have he := h.mono fun n hn => Jump.equation hd hx hn (zoom_ge n)
  obtain ⟨U, hU, hU'⟩ := eventually_iff_exists_mem.mp he
  choose! k hk heq using hU'
  let u (s : Slot) (n : ℕ) := ((J t n).mixed (zoom n) (k n) s : ℂ)
  have hu (s : Slot) : A.Small (u s) :=
    Series.read hd (J t) (ht t) (fun S => hr S t) (h := k)
      (by filter_upwards [hU] with n hn using hk n hn) s
  refine ⟨j+1, _, _, _, _, hu .constant, hu .next, hu .self, hu .both, ?_⟩
  filter_upwards [hU] with n hn
  simpa only [state, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ratCast,
    Pi.add_apply, Pi.mul_apply, u] using congrArg Complex.ofReal (heq n hn)


private abbrev Channel (T : Type) := Unit ⊕ Unit ⊕ T ⊕ (T × Part × Slot)

include hd hx in
theorem action_of_path [Fintype T] (F : IntermediateField ℚ ℂ)
    (h₀ : ∀ᶠ n in along, a n 0 = 0)
    (ha : ∀ᶠ n in along, ∀ i, ∃ t, (J t n).Covers (a n i) (a n (i+1))) :
    JointAction F {(x 0 : ℂ)} := by
  let c (n : ℕ) := center d 0 (window n)
  let P (j : T) := Series.traces hd (J j)
  let v : Channel T → ℕ → ℚ := Sum.elim (fun _ => c) (Sum.elim (fun _ => two.clock)
    (Sum.elim (fun j => (P j).clock) (fun u => Series.term (J u.1) u.2.1 u.2.2)))
  have hv : ∀ j, LinearHeight (v j) := by
    rintro (_|_|j|⟨j,t,s⟩)
    · exact (TruthMines.ContinuedFractions.Alphabet.center_controlled hd) (fun _ => 0)
    · exact two.controlled
    · exact (P j).controlled
    · exact Series.term_controlled hd (J j) t s
  have hc (j) : complexify (P j).clock ∈ parameters F v :=
    ⟨mem_generators v (.inr (.inr (.inl j))), (P j).small⟩
  obtain ⟨B,hB⟩ := System.exists_reads P hv hc
  have ht (j t s) : B.Small (complexify (Series.term (J j) t s)) :=
    B.small ⟨mem_generators v (.inr (.inr (.inr (j,t,s)))), Series.term_small hd (J j) t s⟩
  have hg : B.Small (complexify two.clock) :=
    B.small ⟨mem_generators v (.inr (.inl ())), two.small⟩
  have h₁ : complexify c ∈ level F v 1 := by
    apply pow_le_level
    rw [pow_one]
    exact mem_generators v (.inl ())
  apply B.joint _ h₁
  intro w
  have hfit := read_path hd hx J a ha ht hB w 0
  apply (hfit.mul (hg.fits w) (growth.mono (by norm_num : (-1 : ℝ) ≤ 0) hg.bound)).congr
  filter_upwards [h₀] with n hn
  have hp : (two.step n : ℂ) ≠ 0 := by exact_mod_cast (two.step_pos n).ne'
  simp only [Pi.mul_apply, Pi.sub_apply, state, centered, hn, zoom, c, complexify_apply,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ratCast, Radix.clock, Rat.cast_inv,
    Rat.cast_natCast, Complex.ofReal_natCast]
  rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

end TruthMines.ContinuedFractions
