module

public import TruthMines.ZetaMultiplicity.Energy
import Mathlib.Tactic.Linarith

/-! # Selecting zeros at a prescribed minimum spacing -/

@[expose] public noncomputable section

open Finset Real Filter
open scoped Classical

namespace TruthMines.ZetaMultiplicity

/-- Distinct ordinates in this set are separated at the scale `1 / log T`.
Points with the same ordinate cannot both occur. -/
def Spaced (T : ℝ) (S : Finset ℂ) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 1 ≤ log T * |z.im - w.im|

private lemma parity (S : Finset ℕ) :
    ∃ U ⊆ S, S.card ≤ 2 * U.card ∧ ∀ i ∈ U, ∀ j ∈ U, i % 2 = j % 2 := by
  let p := fun i : ℕ => i % 2 = 0
  have he := card_filter_add_card_filter_not (s := S) p
  by_cases h : S.card ≤ 2 * (S.filter p).card
  · exact ⟨_, filter_subset p S, h, fun i hi j hj =>
      (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm⟩
  refine ⟨_, filter_subset (fun i => ¬p i) S, by omega, ?_⟩
  intro i hi j hj
  have hi' : ¬ i % 2 = 0 := (mem_filter.mp hi).2
  have hj' : ¬ j % 2 = 0 := (mem_filter.mp hj).2
  omega

variable {N : ℕ} {T : ℝ}

private lemma choose_spaced (h : Resolution N T) (S : Finset ℂ) (hs : ∀ z ∈ S, |z.im| ≤ T) :
    ∃ U ⊆ S, Spaced T U ∧ (S.image (fun z => cell N T z.im)).card ≤ 2 * U.card := by
  let f := fun z : ℂ => cell N T z.im
  obtain ⟨V, hv, hc, hp⟩ := parity (S.image f)
  let g (i : ℕ) := Classical.epsilon fun z => z ∈ S ∧ f z = i
  have hg (i : ℕ) (hi : i ∈ V) : g i ∈ S ∧ f (g i) = i :=
    Classical.epsilon_spec (mem_image.mp (hv hi))
  have hi : Set.InjOn g V := by
    intro i hi j hj he
    exact (hg i hi).2.symm.trans ((congrArg f he).trans (hg j hj).2)
  refine ⟨V.image g, ?_, ?_, by rwa [card_image_of_injOn hi]⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact (hg i hi).1
  intro z hz w hw hzw
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
  refine h.separated (hs _ (hg i hi).1) (hs _ (hg j hj).1) ?_ ?_
  · change f (g i) ≠ f (g j)
    rw [(hg i hi).2, (hg j hj).2]
    exact fun e => hzw (congrArg g e)
  change f (g i) % 2 = f (g j) % 2
  rw [(hg i hi).2, (hg j hj).2]
  exact hp i hi j hj

variable (K : Type) [Field K] [NumberField K]

theorem select_cells (h : Resolution N T) (S : Finset ℂ) (hs : ∀ z ∈ S, |z.im| ≤ T) :
    ∃ U ⊆ S, Spaced T U ∧
      (∑ z ∈ S, (multiplicity K z : ℝ))^2 ≤
      (2 * U.card : ℝ) * ∑ k ∈ range (span N T), cellMass K N T S k ^ 2 := by
  let f := fun z : ℂ => cell N T z.im
  let V := S.image f
  obtain ⟨U, hU, hsep, hc⟩ := choose_spaced h S hs
  refine ⟨U, hU, hsep, ?_⟩
  have ht : ∀ z ∈ S, f z ∈ V := fun z hz => mem_image_of_mem f hz
  have hv : V ⊆ range (span N T) := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
    exact h.cell_mem (hs z hz)
  have he : ∑ k ∈ V, cellMass K N T S k = ∑ z ∈ S, (multiplicity K z : ℝ) :=
    sum_fiberwise_of_maps_to ht _
  have hb := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℝ)) (cellMass K N T S)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, he] at hb
  exact hb.trans (mul_le_mul (by exact_mod_cast hc)
    (sum_le_sum_of_subset_of_nonneg hv fun _ _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

end TruthMines.ZetaMultiplicity
