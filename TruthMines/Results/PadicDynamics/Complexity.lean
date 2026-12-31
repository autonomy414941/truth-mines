module

public import TruthMines.Results.PadicDynamics.Reading
import TruthMines.Results.PadicDynamics.Compression

/-!
# Large states force superlinear complexity

Low complexity along a subsequence supplies just one finite table.
Its decomposition applies at every precision, even when the starting
point is moved with the scale.
-/

public section
noncomputable section

namespace TruthMines.PadicDynamics

open Core.NumberTheory Arith Core.Combinatorics.Words Filter
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion (Key)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {v w : Place K} {y : ℕ → K}
  {r t : ℤ → K} {d : ℕ → ℤ} {B : ℕ} {τ : ℕ → ℕ}

private theorem read [Sampling] [Fintype (Set.range d)] (H : Orbit v r t d y)
    (hy : Large w y τ) {x : Key d B → ℕ → K} {P : ℕ → ℕ → Prop}
    (hs : ∀ᶠ n in along, Steps r t d B n (fun a => x a n) (P n))
    (h₀ : ∀ᶠ n in along, P n (τ n)) (L : ℕ) :
    ∃ i : ℕ → ℕ, (∀ᶠ n in along, τ n + L*n ≤ i n ∧ i n ≤ τ n + L*(B+2)*n ∧ P n (i n)) ∧
      Covered w (y ∘ τ) x (accum r t d τ i) := by
  induction L with
  | zero =>
    exact ⟨τ,h₀.mono fun n hn => by simp [hn],.initial⟩
  | succ L ih =>
    obtain ⟨i,hi,hp⟩ := ih
    have hex := (hs.and hi).mono fun n hn => hn.1 (i n) hn.2.2.2
    obtain ⟨a,ha⟩ := Ultrafilter.eventually_exists_iff.mp hex
    obtain ⟨b,hb⟩ := Ultrafilter.eventually_exists_iff.mp ha
    obtain ⟨c,hc⟩ := Ultrafilter.eventually_exists_iff.mp hb
    obtain ⟨s,h,h'⟩ := eventually_iff_exists_mem.mp hc
    choose! k u j hj hj' hik hku huj hP h₁ h₂ h₃ using h'
    have hlen : ∀ᶠ n in along,
        τ n + (L+1)*n ≤ j n ∧ j n ≤ τ n + (L+1)*(B+2)*n ∧ P n (j n) := by
      filter_upwards [h,hi] with n hn hn'
      rw [Nat.succ_mul, Nat.succ_mul, add_mul (L*(B+2))]
      exact ⟨by have := hj n hn; omega, by have := hj' n hn; omega,hP n hn⟩
    have hi' : Within τ i := ⟨L*(B+2),hi.mono fun _ hn => ⟨by omega,hn.2.1⟩⟩
    have hk : Within τ k := by
      refine ⟨(L+1)*(B+2),?_⟩
      filter_upwards [h,hi,hlen] with n hn hi' hj'
      exact ⟨(Nat.le_add_right ..).trans (hi'.1.trans (hik n hn)),
        (hku n hn).trans ((huj n hn).trans hj'.2.1)⟩
    have hu : Within τ u := by
      refine ⟨(L+1)*(B+2),?_⟩
      filter_upwards [h,hi,hlen] with n hn hi' hj'
      exact ⟨(Nat.le_add_right ..).trans (hi'.1.trans ((hik n hn).trans (hku n hn))),
        (huj n hn).trans hj'.2.1⟩
    have hj'' : Within τ j := ⟨(L+1)*(B+2),hlen.mono fun _ hn => ⟨by omega,hn.2.1⟩⟩
    have hp' := hp.normal H hy hi' hk a (by
      filter_upwards [h] with n hn; exact ⟨hik n hn,h₁ n hn⟩)
    have hp'' := hp'.loop H hy hk hu b (by
      filter_upwards [h] with n hn; exact ⟨hku n hn,h₂ n hn⟩)
    exact ⟨j,hlen,hp''.normal H hy hu hj'' c (by
      filter_upwards [h] with n hn; exact ⟨huj n hn,h₃ n hn⟩)⟩

theorem large_complexity (H : Orbit v r t d y)
    (h : ∀ [_inst : Sampling], ∃ τ : ℕ → ℕ, Moderate (y ∘ τ) ∧ Large w y τ) :
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop := by
  by_contra hf
  obtain ⟨B,hB⟩ := few_blocks_of_not_growth H.finite hf
  obtain ⟨s,hs⟩ := sampling_of_frequently hB
  obtain ⟨τ,hm,hy⟩ := h (_inst := s)
  obtain ⟨C,hC⟩ := H.cost
  have ht := (((eventually_gt_atTop 0).filter_mono along_le).and hs).mono fun n hn =>
    compress H hC (τ n) hn.1 hn.2
  obtain ⟨S,hS,hS'⟩ := eventually_iff_exists_mem.mp ht
  choose! z P hz h₀ hstep using hS'
  let x (a : Key d B) (n : ℕ) := z n a
  let : Fintype (Set.range d) := H.finite.fintype
  apply impossible H hy hm (x := x)
  · intro a
    have := hC.nonneg
    refine moderate_iff.mpr ⟨(3 + (B+1 : ℝ)) * C + 1, by positivity, ?_⟩
    filter_upwards [hS] with n hn
    rw [add_mul _ 1, one_mul]
    exact (hz n hn a).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · intro L
    obtain ⟨i,hi,hp⟩ := read (x := x) (P := P) H hy
      (by filter_upwards [hS] with n hn; exact hstep n hn)
      (by filter_upwards [hS] with n hn; exact h₀ n hn) L
    exact ⟨i,hi.mono fun _ h => h.1,hp⟩

end TruthMines.PadicDynamics
