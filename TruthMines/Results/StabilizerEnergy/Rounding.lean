module

public import TruthMines.Results.StabilizerEnergy.Diagonal
import Mathlib.Tactic.Linarith
@[expose] public section

set_option autoImplicit false

open Finset TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl
noncomputable section

variable {n m : ℕ}

/-! ## Recover the full expectation from one commuting truncation -/

theorem pair_of_nonzero {p : Word n} {w : Vec n} (hne : ⟪w, pauli p w⟫_ℂ ≠ 0) :
    ∃ x, w x ≠ 0 ∧ w (x + p.1) ≠ 0 := by
  by_contra! ha
  apply hne
  rw [PiLp.inner_apply]
  apply sum_eq_zero
  intro x _
  by_cases hx : w x = 0
  · simp [hx]
  · simp [pauli_apply, ha x hx]

theorem in_both {A B : Block n} {p : Word n} {w : Vec n}
    (hf : ∀ x y, w x ≠ 0 → w y ≠ 0 → Law.join (fiber A) (fiber B) x =
      Law.join (fiber A) (fiber B) y) (hne : ⟪w, pauli p w⟫_ℂ ≠ 0) :
    p.1 ∈ shifts A ∧ p.1 ∈ shifts B := by
  obtain ⟨x, hx, hy⟩ := pair_of_nonzero hne
  have hh := hf _ _ hy hx
  simpa only [Law.join, Prod.mk.injEq, fiber_eq, add_sub_cancel_left] using hh

theorem mask_fiber {α : Type} (v : Vec n) (f : Bits n → α) (a : α) :
    ∀ x y, normalized (mask v f a) x ≠ 0 → normalized (mask v f a) y ≠ 0 → f x = f y := by
  have hk (x : Bits n) (hx : normalized (mask v f a) x ≠ 0) : f x = a := by
    by_contra hn
    exact hx (by simp [normalized, PiLp.smul_apply, mask_apply, hn])
  exact fun x y hx hy => (hk x hx).trans (hk y hy).symm

theorem below_mean {α : Type} [Fintype α] (P : Law α) (f : α → ℝ) :
    ∃ x, 0 < P.w x ∧ f x ≤ P.mean f := by
  let F := univ.filter fun x => 0 < P.w x
  have hn : F.Nonempty := by
    by_contra h
    have hz : ∑ x, P.w x = 0 := by
      apply sum_eq_zero
      intro x _
      exact le_antisymm (not_lt.mp fun hx => h ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩)
        (P.nonneg _)
    exact one_ne_zero (P.total.symm.trans hz)
  obtain ⟨x, hx, hmin⟩ := exists_min_image F f hn
  exact ⟨x, (mem_filter.mp hx).2,
    P.le_mean fun y hy => hmin y (mem_filter.mpr ⟨mem_univ _, hy⟩)⟩

namespace Model

variable (S : Model n m) (I : Finset (Fin m)) (T : Finset (Word n))

/-- Keep only the words of T on the available indices I. -/
def truncated : Op n :=
  ∑ i ∈ I, ∑ p ∈ (elements (S.block i)).filter (· ∈ T), S.coeff i p • pauli p

theorem truncated_energy (w : Vec n)
    (hz : ∀ i ∈ I, ∀ p ∈ S.block i, p ∉ T → ⟪w, pauli p w⟫_ℂ = 0) :
    energy (S.truncated I T) w = ∑ i ∈ I, energy (S.term i) w := by
  rw [truncated, energy_sum]
  apply sum_congr rfl
  intro i hi
  rw [term, energy_sum, energy_sum]
  apply sum_subset (filter_subset _ _)
  intro p hp hn
  have ht : p ∉ T := fun hm => hn (mem_filter.mpr ⟨hp, hm⟩)
  rw [energy, LinearMap.smul_apply, inner_smul_right, hz i hi p (mem_elements.mp hp) ht]
  simp

theorem truncated_commutes (ht : ∀ p, p ∈ T ↔ ∀ q ∈ T, Compatible p q)
    (p : Word n) (hp : p ∈ T) (x : Vec n) :
    S.truncated I T (spin p x) = spin p (S.truncated I T x) := by
  simp only [truncated, LinearMap.sum_apply, map_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro q hq
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, spin_move ((ht p).mp hp q
    (mem_filter.mp hq).2)]

variable {S I} {A B : Block n} {g : ℕ} {P : Block n → ℝ} {τ : ℝ}

theorem Admissible.round (ha : S.Admissible P g τ I A B) (w : Vec n) (hw : ‖w‖ = 1)
    (hf : ∀ x y, w x ≠ 0 → w y ≠ 0 → Law.join (fiber A) (fiber B) x =
      Law.join (fiber A) (fiber B) y) :
    ∃ u : Vec n, Stabilizer u ∧ ∑ i ∈ I, energy (S.term i) u ≤ ∑ i ∈ I, energy (S.term i) w := by
  let U : Finset (Word n) := univ.filter fun p =>
    (∃ i ∈ I, p ∈ S.block i) ∧ ⟪w, pauli p w⟫_ℂ ≠ 0
  have hc : ∀ p ∈ U, ∀ q ∈ U, Compatible p q := by
    intro p hp q hq
    obtain ⟨_, ⟨i, hi, hp⟩, hp'⟩ := mem_filter.mp hp
    obtain ⟨_, ⟨j, hj, hq⟩, hq'⟩ := mem_filter.mp hq
    exact two_sides ha.across (ha.right i hi) (ha.left j hj) hp hq
      (in_both hf hp').1 (in_both hf hq').2
  obtain ⟨T, hut, ht⟩ := extend_words U hc
  obtain ⟨u, hu, he, hz⟩ := diagonalize T (S.truncated I T) ht (S.truncated_commutes I T ht) w hw
  have hw' : ∀ i ∈ I, ∀ p ∈ S.block i, p ∉ T → ⟪w, pauli p w⟫_ℂ = 0 := by
    intro i hi p hp hn
    by_contra h
    exact hn (hut (mem_filter.mpr ⟨mem_univ _, ⟨i, hi, hp⟩, h⟩))
  rw [S.truncated_energy I T w hw', S.truncated_energy I T u (fun _ _ p _ => hz p)] at he
  exact ⟨u, hu, he⟩

theorem round_available (S : Model n m) (h : S.Effects) (v : Vec n) (hv : ‖v‖ = 1)
    {s : ℝ} (hs : 0 < s) (ha : S.Admissible (fun A => (born v hv).info (fiber A)) g (s ^ 2) I A B)
    (hl : ∀ i ∈ I, (born v hv).info (fiber A) - (born v hv).info (fiber (A ⊔ S.block i)) ≤ s ^ 2)
    (hr : ∀ i ∈ I, (born v hv).info (fiber B) - (born v hv).info (fiber (B ⊔ S.block i)) ≤ s ^ 2) :
    ∃ u : Vec n, Stabilizer u ∧
      ∑ i ∈ I, energy (S.term i) u ≤ ∑ i ∈ I, (energy (S.term i) v + 4 * s) := by
  let f := Law.join (fiber A) (fiber B)
  let F := fun x i => energy (S.term i) (normalized (mask v f (f x)))
  obtain ⟨x, hx, he⟩ := below_mean (born v hv) (fun x => ∑ i ∈ I, F x i)
  rw [(born v hv).sum_mean I F] at he
  obtain ⟨u, hu, hb⟩ := ha.round _ (norm_normalized (mask_ne v hv hx f)) (mask_fiber v f _)
  refine ⟨u, hu, hb.trans (he.trans ?_)⟩
  exact sum_le_sum fun i hi => joint_cost v hv S h A B hs i (hl i hi) (hr i hi)

theorem mean_bound (S : Model n m) (h : S.Effects) (hd : S.Degree g)
    (v : Vec n) (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 < s) :
    ∃ u : Vec n, Stabilizer u ∧ energy S.hamiltonian u ≤
      energy S.hamiltonian v + 4 * m * s + 4 * g * (born v hv).entropy / s ^ 2 := by
  have hs' := pow_pos hs 2
  obtain ⟨I, A, B, ha, hi, hl, hr⟩ := S.select_blocks
    (fun A => (born v hv).info (fiber A)) (fun _ => info_nonneg _ _) hd hs'
  rw [fiber_bot] at hi
  obtain ⟨u, hu, he⟩ := S.round_available h v hv hs ha hl hr
  have hcard : (I.card : ℝ) ≤ m := by
    exact_mod_cast (card_le_univ I).trans_eq (Fintype.card_fin _)
  have hc : ((Iᶜ : Finset (Fin m)).card : ℝ) + I.card = m := by
    exact_mod_cast (card_compl_add_card I).trans (Fintype.card_fin _)
  have hu' : ∑ i ∈ Iᶜ, energy (S.term i) u ≤ (Iᶜ : Finset (Fin m)).card := by
    calc
      _ ≤ ∑ _i ∈ Iᶜ, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        exact (le_abs_self _).trans (by simpa [hu.1] using energy_bound (h.contract i) u)
      _ = _ := by simp
  have hv' : 0 ≤ ∑ i ∈ Iᶜ, energy (S.term i) v := sum_nonneg fun i _ => h.nonneg _ _
  have hi' := (le_div_iff₀ hs').mpr hi
  have hc' := mul_le_mul_of_nonneg_right hcard hs.le
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at he
  refine ⟨u, hu, ?_⟩
  rw [hamiltonian, energy_sum, energy_sum, ← sum_add_sum_compl I, ← sum_add_sum_compl I
    (fun i => energy (S.term i) v)]
  rw [div_eq_mul_inv] at hi' ⊢
  linarith only [he, hu', hv', hc, hi', hcard, hc']

end Model

end
end TruthMines.Results.StabilizerEnergy
