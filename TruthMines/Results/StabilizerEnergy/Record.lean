module

public import TruthMines.Results.StabilizerEnergy.MixedRounding
public import TruthMines.Results.StabilizerEnergy.Post
import Mathlib.Tactic.Linarith

/-!
# Every ordered record still has high conditional energy
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

namespace Model

variable {n m g j : ℕ} {S : Model n m} {ω ρ : Density n} {R a s : ℝ}

/-- Sufficient data retained from a record of j tests. The number of distinct
touched indices can be smaller than j. -/
def Record (S : Model n m) (ω : Density n) (g : ℕ) (s R : ℝ) (j : ℕ) (ρ : Density n) : Prop :=
  ∃ (A : Block n) (I : Finset (Fin m)) (D : ℝ),
    (∀ i ∉ I, Across A (S.block i)) ∧ I.card ≤ j*g ∧ 0 < D ∧
    Real.log D ≤ Real.log R + 4*s*j ∧ ρ.guarded ω A D

theorem start_record (S : Model n m) (g : ℕ) (s : ℝ) (hr : 0 < R) (h : ρ.below ω R) :
    S.Record ω g s R 0 ρ := by
  refine ⟨⊥, ∅, R, fun _ _ => across_bot _, by simp, hr, by simp, ?_⟩
  exact fun σ _ => h.all_tests σ

theorem Record.step (he : S.Record ω g s R j ρ) (h : S.Effects) (hd : S.Degree g)
    (hs : 0 < s) (hs' : s ≤ 1/2) (hs1 : s < 1) (i : Fin m) :
    S.Record ω g s R (j+1) (ρ.pass h i hs hs1) := by
  obtain ⟨A, I, D, hx, hc, hp, hl, hg⟩ := he
  have ht := ρ.prob_pos h i hs hs1
  refine ⟨A ⊔ S.block i, I ∪ S.neighbors i, D / ρ.prob (weak (S.term i) s),
    ?_, ?_, div_pos hp ht, ?_, hg.pass h i hs hs1⟩
  · intro k hk
    refine (hx k (fun e => hk (mem_union_left _ e))).grow ?_
    by_contra hn
    exact hk (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Or.inr hn⟩))
  · rw [Nat.add_mul, one_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add hc (hd i))
  · rw [Real.log_div hp.ne' ht.ne', Nat.cast_add, Nat.cast_one]
    linarith only [hl, ρ.prob_log h i hs hs']

theorem touched_energy (h : S.Effects) {A : Block n} (ρ : Density n)
    {I : Finset (Fin m)} (hx : ∀ i ∉ I, Across A (S.block i)) :
    (ρ.averaged A).avg S.hamiltonian ≤ ρ.avg S.hamiltonian + I.card := by
  have he : ∑ i ∈ Iᶜ, (ρ.averaged A).avg (S.term i) = ∑ i ∈ Iᶜ, ρ.avg (S.term i) := by
    apply sum_congr rfl
    intro i hi
    rw [Density.avg_averaged, S.twirl_term A i (hx _ (mem_compl.mp hi))]
  have hu : ∑ i ∈ I, (ρ.averaged A).avg (S.term i) ≤ (I.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ I, (1 : ℝ) := sum_le_sum fun i _ => (ρ.averaged A).avg_upper (h.contract i)
      _ = _ := by simp
  have hp : 0 ≤ ∑ i ∈ I, ρ.avg (S.term i) :=
    sum_nonneg fun i _ => ρ.avg_nonneg (h.nonneg i)
  rw [hamiltonian, Density.avg_sum, Density.avg_sum, ← sum_add_sum_compl I,
    ← sum_add_sum_compl I (fun i => ρ.avg (S.term i)), he]
  linarith only [hu, hp]

theorem Record.energy_floor (he : S.Record ω g s R j ρ) (h : S.Effects) (hd : S.Degree g)
    (hs : 0 < s) (hs' : s ≤ 1) (hω : ω.diagonal)
    (hb : ∀ u, Stabilizer u → (a + 16*s) * m ≤ energy S.hamiltonian u)
    (hl : g * Real.log R ≤ s^3 * m) (hj : 4 * (g : ℝ) * j ≤ s^2 * m) :
    (a + 3*s) * m ≤ ρ.avg S.hamiltonian := by
  obtain ⟨A, I, D, hx, hc, hp, hd', hg⟩ := he
  have hc' : (I.card : ℝ) ≤ (j : ℝ) * g := by exact_mod_cast hc
  have ht := touched_energy h ρ hx
  obtain ⟨u, hu, hm⟩ := S.mixed_mean (ρ.averaged A) h hd hs
  have hg' := mul_le_mul_of_nonneg_left ((hg.coherence hp hω).trans hd')
    (Nat.cast_nonneg (α := ℝ) g)
  have hcost : 2 * g * (ρ.averaged A).coherence / s^2 ≤ 4*m*s := by
    apply (div_le_iff₀ (pow_pos hs 2)).mpr
    linarith only [hg', hl, mul_le_mul_of_nonneg_left hj hs.le]
  have hjs : (j : ℝ) * g ≤ s*m := by
    have hle := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs.le hs')
      (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hj, hle, mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) m)]
  linarith only [hb u hu, hm, ht, hc', hcost, hjs, mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) m)]

end Model

end TruthMines.Results.StabilizerEnergy
