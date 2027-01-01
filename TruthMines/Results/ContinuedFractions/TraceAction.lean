module

public import TruthMines.Results.ContinuedFractions.ExponentSteps

/-!
# Multiplication by a selected trace quotient

For any finite list of exponents the same family works at every
precision. The extra inverse denominator in the trace identity belongs
to the small parameter space, so the ordinary degree cost is zero.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter Submodule
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along)

variable [Sampling] {F : IntermediateField ℚ ℂ} {ι κ : Type} {x : ι → ℕ → ℚ}
    {w : ℝ} {a b : ℕ → ℂ}

theorem growth_of_eventuallyEq (h : a =ᶠ[along] b) : a - b ∈ growth w := by
  apply mem_growth
  filter_upwards [h] with n hn
  rw [Pi.sub_apply, hn, sub_self, norm_zero]
  exact (scale_pos _ _).le

theorem mem_of_eventuallyEq {V : Submodule F (ℕ → ℂ)}
    (h : a =ᶠ[along] b) (hb : b ∈ V) :
    a ∈ V ⊔ (growth w).restrictScalars F :=
  mem_sup.mpr ⟨b,hb,_,growth_of_eventuallyEq h,add_sub_cancel ..⟩

theorem mem_sup_congr {V : Submodule F (ℕ → ℂ)} (h : a =ᶠ[along] b)
    (hb : b ∈ V ⊔ (growth w).restrictScalars F) : a ∈ V ⊔ (growth w).restrictScalars F := by
  rw [← sub_add_cancel a b]
  exact Submodule.add_mem _ (mem_sup_right (growth_of_eventuallyEq h)) hb

theorem parameter_level {u : ℕ → ℂ} (h : u ∈ parameters F x) : u ∈ level F x 0 := by
  apply mem_iSup_of_mem 1
  rwa [pow_zero, one_mul, pow_one]

namespace TraceScale

variable [Fintype κ] {P : TraceScale} {f : κ → ℕ → ℕ}
    {r : ℕ} {s : ℕ → ℕ}

private theorem factor (h : ∃ b, P.InBox f r b ∧ P.expnt f b =ᶠ[along] s)
    (hu : a ∈ level F x 0) :
    a * complexify (P.entry s) ∈ level F x 0 * (P.family f).span F r ⊔
      (growth (-w)).restrictScalars F := by
  obtain ⟨b,hb,he⟩ := h
  refine mem_of_eventuallyEq ?_ (mul_mem_mul hu (hb.mem F))
  filter_upwards [he] with n hn
  simp only [Pi.mul_apply, complexify_apply, entry, hn]

private theorem signed (h : ∃ b, P.InBox f r b ∧ P.expnt f b =ᶠ[along] s)
    (hc : complexify P.clock ∈ parameters F x) (t : ℕ → ℕ) :
    complexify (fun n => (P.period n).sign (t n) *
        ((P.period n).invDen * P.entry s n)) ∈
      level F x 0 * (P.family f).span F r ⊔ (growth (-w)).restrictScalars F := by
  obtain ⟨b,hb,he⟩ := h
  have hh := mul_mem_mul (parameter_level hc) (hb.mem F)
  rcases (Ultrafilter.eventually_or (f := Sampling.filter)).mp
    (Eventually.of_forall fun n => (P.period n).sign_cases (t n)) with hs|hs
  · refine mem_of_eventuallyEq ?_ hh
    filter_upwards [hs,he] with n hn hn'
    simp only [complexify_apply, hn, one_mul, Pi.mul_apply, entry, hn', clock, Rat.cast_mul]
  · refine mem_of_eventuallyEq ?_ (Submodule.neg_mem _ hh)
    filter_upwards [hs,he] with n hn hn'
    simp only [complexify_apply, hn, neg_one_mul, Pi.neg_apply, Pi.mul_apply, entry, hn', clock,
      Rat.cast_mul, Rat.cast_neg]

theorem acts (hc : complexify P.clock ∈ parameters F x) (i : κ)
    (hi : ∀ᶠ n in along, f i n ≤ P.length n) (w : ℝ) :
    Acts F x (P.family f) w 0 1 (complexify (P.entry (f i))) := by
  apply Acts.of_basis
  intro r j
  let a : P.Index f r := j
  let s := P.expnt f a.val
  let t := f i
  have ha := a.property
  have hd := signed (w := w) (ha.diff i hi) hc (fun n => min (s n) (t n))
  by_cases h : ∀ᶠ n in along, s n + t n ≤ P.length n
  · have hs := factor (w := w) (ha.sum i h) (parameter_level hc)
    convert Submodule.add_mem _ hs hd using 1
    change complexify (P.entry s) * complexify (P.entry t) = _
    funext n
    simp only [Pi.mul_apply, Pi.add_apply, complexify_apply, ← Rat.cast_mul, ← Rat.cast_add]
    exact congrArg (fun q : ℚ => (q : ℂ)) ((P.period n).product_short (s := s n) (t := t n))
  · have hl : ∀ᶠ n in along, P.length n < s n + t n :=
      (Ultrafilter.eventually_not.mpr h).mono fun _ => lt_of_not_ge
    obtain ⟨h₁,h₂⟩ := ha.carry i hi hl
    have hu := factor (w := w) h₁ (level_one F x 0)
    have hv := signed (w := w) h₂ hc (fun n => s n + t n - P.length n)
    have hz := Submodule.add_mem _ (Submodule.sub_mem _ hu hv) hd
    refine mem_sup_congr ?_ hz
    change complexify (P.entry s) * complexify (P.entry t) =ᶠ[along] _
    filter_upwards [ha.le, hi, hl] with n hn hn' hsum
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, complexify_apply, one_mul,
      ← Rat.cast_mul, ← Rat.cast_add, ← Rat.cast_sub]
    exact congrArg (fun q : ℚ => (q : ℂ)) ((P.period n).product_long hn hn' hsum)

end TraceScale
end TruthMines.ContinuedFractions
