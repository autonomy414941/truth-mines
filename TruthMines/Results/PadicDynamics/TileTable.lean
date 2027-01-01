module

public import TruthMines.Results.PadicDynamics.Anchors
public import TruthMines.Results.PadicDynamics.Returns
public import TruthMines.Results.PadicDynamics.Reading

/-!
# A table for reading from the common starting point

One entry for each tile suffices, augmented by the two entries
for a short return at the beginning. All occurrences of a tile
give the same translation.
-/

public section
noncomputable section

namespace TruthMines.PadicDynamics

open Core.NumberTheory Arith Core.Combinatorics.Words Cobham Filter
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable {K A : Type} [Field K] [NumberField K] [Sampling]
  {v w : Place K} {y : ℕ → K} {r t : ℤ → K} {d : ℕ → ℤ}
  {W : A → ℕ → List ℤ} {D M : ℕ} {τ k e : ℕ → ℕ}

private theorem tiles (H : Orbit v r t d y) (T : Tiles d W D M) :
    ∃ U : A → ℕ → K, (∀ a, Moderate (U a)) ∧ ∀ a n i, Spells d i (W a n) →
      part r t d i (W a n).length = U a n := by
  let S (a : A) (n : ℕ) := {i | Spells d i (W a n)}
  let j (a : A) (n : ℕ) := sInf (S a n)
  refine ⟨fun a n => part r t d (j a n) (W a n).length,fun a => ?_,fun a n i hi => ?_⟩
  · obtain ⟨C,hC,-,hb⟩ := H.budget
    refine moderate_iff.mpr ⟨C*M+1,by positivity,?_⟩
    filter_upwards [T.bound] with n hn
    refine (hb (j a n) (W a n).length).1.trans ?_
    rw [add_mul, mul_assoc]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hn a) hC) (by positivity)
  · have hj : Spells d (j a n) (W a n) := Nat.sInf_mem (s := S a n) ⟨i,hi⟩
    apply part_eq
    simpa only [add_zero] using hi.agree hj (m := (W a n).length) (t := 0) (by simp)

private theorem entrances (H : Orbit v r t d y) (τ : ℕ → ℕ) :
    ∃ P Q : ℕ → K, Moderate P ∧ Moderate Q ∧
      ∀ n j, ReturnsTo d n (τ n) j →
        ∃ i, τ n ≤ i ∧ i ≤ j ∧ part r t d (τ n) (i-τ n) = P n ∧
          part r t d i (j-i) = (1 - ratio r d i (j-i)) * Q n := by
  obtain ⟨C,hC⟩ := H.cost
  let R (n i s : ℕ) := i = τ n ∧ s < n ∧ block d (2*n) (i+s) = block d (2*n) (τ n)
  have he (n : ℕ) : Links d (2*n) n (R n) := by
    refine ⟨le_rfl,fun h => h.2.1,fun {_ _ _ _} hi hj => ?_,fun {_ _ _ _} hi hj => ?_⟩
    · rw [hi.1,hj.1]
    · exact hi.2.2.trans hj.2.2.symm
  choose P Q hp hq hu using fun n => short H hC (he n)
  have hn := hC.nonneg
  refine ⟨P,Q,moderate_iff.mpr ⟨C+1,by positivity,.of_forall fun n => ?_⟩,
    moderate_iff.mpr ⟨3*C+1,by positivity,.of_forall fun n => ?_⟩,fun n j hj => ?_⟩
  · rw [add_mul]
    exact (hp n).trans (le_add_of_nonneg_right (by positivity))
  · rw [add_mul]
    exact (hq n).trans (le_add_of_nonneg_right (by positivity))
  · have hr : R n (τ n) (j-τ n) := by
      obtain ⟨h₁,h₂,h₃⟩ := hj
      exact ⟨rfl,by omega, by rw [Nat.add_sub_of_le h₁,h₃]⟩
    simpa only [Nat.add_sub_of_le hj.1] using hu n _ _ hr

variable [Fintype A]

theorem read_tiles (H : Orbit v r t d y) (T : Tiles d W D M) (hy : Large w y τ) :
    ∃ x : A ⊕ Bool → ℕ → K, (∀ a, Moderate (x a)) ∧
      ∀ (l : List A) (k e : ℕ → ℕ), Segment d W k e l →
        (∀ᶠ n in along, ReturnsTo d n (τ n) (k n)) →
        Covered w (y ∘ τ) x (accum r t d τ e) := by
  obtain ⟨U,hU,hU'⟩ := tiles H T
  obtain ⟨P,Q,hp,hq,hu⟩ := entrances H τ
  let x : A ⊕ Bool → ℕ → K := Sum.elim U (fun b => if b then Q else P)
  refine ⟨x,?_,fun l k e hs hk => ?_⟩
  · rintro (a | b)
    · exact hU a
    · cases b
      · exact hp
      · exact hq
  have hw : Within τ k := ⟨1,hk.mono fun _ h => ⟨h.1,by rw [one_mul]; exact h.2.1.le⟩⟩
  have he : Covered w (y ∘ τ) x (accum r t d τ k) := by
    obtain ⟨S,hS,hS'⟩ := eventually_iff_exists_mem.mp hk
    choose! i hi hij hi' hij' using fun n hn => hu n _ (hS' n hn)
    have hiw : Within τ i := by
      refine ⟨1,?_⟩
      filter_upwards [hS,hk] with n hn hn'
      rw [one_mul]
      exact ⟨hi _ hn,(hij _ hn).trans hn'.2.1.le⟩
    have hτ : Within τ τ := ⟨0,.of_forall fun n => by simp⟩
    have h₀ : Covered w (y ∘ τ) x (accum r t d τ τ) := .initial
    have h₁ := h₀.normal H hy hτ hiw (.inr false) (by
      filter_upwards [hS] with n hn; exact ⟨hi n hn,hi' n hn⟩)
    exact h₁.loop H hy hiw hw (.inr true) (by
      filter_upwards [hS] with n hn; exact ⟨hij n hn,hij' n hn⟩)
  clear hk
  induction l generalizing k with
  | nil =>
    obtain ⟨c,hc,hc',hgap⟩ := he
    refine ⟨c,hc,hc'.trans ?_,hgap⟩
    filter_upwards [hs] with n hn
    have h : k n = e n := hn.2
    rw [accum,accum,h]
  | cons a l ih =>
    let j (n : ℕ) := k n + (W a n).length
    have hw' : Within τ j := by
      obtain ⟨L,hL⟩ := hw
      refine ⟨L+M,?_⟩
      filter_upwards [hL,T.bound] with n hn hu
      dsimp only [j]
      rw [add_mul]
      have := hu a
      omega
    apply ih j hs.tail hw'
    apply he.normal H hy hw hw' (.inl a)
    filter_upwards [hs.head] with n hn
    dsimp only [j]
    rw [Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right ..,hU' a n _ hn⟩

end TruthMines.PadicDynamics
