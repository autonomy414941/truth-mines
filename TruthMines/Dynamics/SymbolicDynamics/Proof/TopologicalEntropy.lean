/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Dynamics.SymbolicDynamics.Statement
import TruthMines.Dynamics.SymbolicDynamics.Proof.CurtisHedlundLyndon
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Topological Entropy of Subshifts

Proves:
- `Claim.topological_entropy_tendsto` (Lind & Marcus 2021, Definition 4.1.1, Proposition 4.1.8)
- `Claim.topological_entropy_factor_le` (Lind & Marcus 2021, Proposition 4.1.9)
-/

set_option autoImplicit false

@[expose] public section

open SymbolicDynamics.FullShift Set Filter

namespace TruthMines.Dynamics.SymbolicDynamics

theorem wordCount_pos_of_nonempty {A : Type*} [TopologicalSpace A] [Finite A]
    (X : Subshift A ℤ) (hne : X.carrier.Nonempty) (n : ℕ) :
    1 ≤ wordCount X n := by
  rcases hne with ⟨x₀, hx₀⟩
  have hpos : 0 < wordCount X n := by
    unfold wordCount
    rw [Nat.card_pos_iff]
    exact ⟨⟨⟨fun k : Fin n => x₀ (k : ℤ), ⟨x₀, hx₀, fun _ => rfl⟩⟩⟩, Subtype.finite⟩
  exact hpos

theorem wordCount_submultiplicative {A : Type*} [TopologicalSpace A] [Finite A]
    (X : Subshift A ℤ) (m n : ℕ) :
    wordCount X (m + n) ≤ wordCount X m * wordCount X n := by
  let f : {w : Fin (m + n) → A // IsWord X (m + n) w} →
      {u : Fin m → A // IsWord X m u} × {v : Fin n → A // IsWord X n v} :=
    fun w =>
      (⟨fun k => w.1 (Fin.castAdd n k), by
        rcases w.2 with ⟨x, hx, hxw⟩
        exact ⟨x, hx, fun k => hxw (Fin.castAdd n k)⟩⟩,
       ⟨fun k => w.1 (Fin.natAdd m k), by
        rcases w.2 with ⟨x, hx, hxw⟩
        refine ⟨shift (m : ℤ) x, X.mapsTo (m : ℤ) hx, fun k => ?_⟩
        simpa [shift, Fin.val_natAdd, Nat.cast_add] using hxw (Fin.natAdd m k)⟩)
  have hfinj : Function.Injective f := by
    intro w₁ w₂ hEq
    have h1 := congrArg (fun p => p.1.1) hEq
    have h2 := congrArg (fun p => p.2.1) hEq
    apply Subtype.ext
    funext k
    by_cases hk : k.1 < m
    · have hk_eq : k = Fin.castAdd n ⟨k.1, hk⟩ := by ext; rfl
      rw [hk_eq]
      exact congrFun h1 ⟨k.1, hk⟩
    · have hk_eq : k = Fin.natAdd m ⟨k.1 - m, by omega⟩ := by ext; simp; omega
      rw [hk_eq]
      exact congrFun h2 ⟨k.1 - m, by omega⟩
  unfold wordCount
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective f hfinj

private theorem subadditive_log_wordCount {A : Type*} [TopologicalSpace A] [Finite A]
    (X : Subshift A ℤ) (hne : X.carrier.Nonempty) :
    Subadditive (fun n : ℕ => Real.log (wordCount X n : ℝ)) := by
  intro m n
  have hm_pos : (0 : ℝ) < (wordCount X m : ℝ) := by
    exact_mod_cast (wordCount_pos_of_nonempty X hne m)
  have hn_pos : (0 : ℝ) < (wordCount X n : ℝ) := by
    exact_mod_cast (wordCount_pos_of_nonempty X hne n)
  have hmn_pos : (0 : ℝ) < (wordCount X (m + n) : ℝ) := by
    exact_mod_cast (wordCount_pos_of_nonempty X hne (m + n))
  have hle : (wordCount X (m + n) : ℝ) ≤ (wordCount X m : ℝ) * (wordCount X n : ℝ) := by
    exact_mod_cast wordCount_submultiplicative X m n
  calc
    Real.log (wordCount X (m + n) : ℝ)
        ≤ Real.log ((wordCount X m : ℝ) * (wordCount X n : ℝ)) :=
          Real.log_le_log hmn_pos hle
    _ = Real.log (wordCount X m : ℝ) + Real.log (wordCount X n : ℝ) :=
          Real.log_mul hm_pos.ne' hn_pos.ne'

theorem topological_entropy_tendsto_proof.{u} : Claim.topological_entropy_tendsto.{u} := by
  intro A _ _ _ X hne
  have hsub : Subadditive (fun n : ℕ => Real.log (wordCount X n : ℝ)) :=
    subadditive_log_wordCount X hne
  have hbdd : BddBelow (Set.range fun n : ℕ => Real.log (wordCount X n : ℝ) / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : (1 : ℝ) ≤ (wordCount X n : ℝ) := by
      exact_mod_cast wordCount_pos_of_nonempty X hne n
    exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)
  have ht := hsub.tendsto_lim hbdd
  have hlim : hsub.lim = topologicalEntropy X := by
    rw [Subadditive.lim]
    rfl
  rwa [hlim] at ht

private theorem tendsto_add_div_self (c : ℕ) :
    Tendsto (fun n : ℕ => ((n + c : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
  have hdiv : Tendsto (fun n : ℕ => (c : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)
  have hsum : Tendsto (fun n : ℕ => (1 : ℝ) + (c : ℝ) / (n : ℝ)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hdiv
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp [hn']

private theorem topological_entropy_factor_le_aux {A B : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (X : Subshift A ℤ) (Y : Subshift B ℤ) (hXne : X.carrier.Nonempty)
    (hfac : IsFactor X Y) :
    topologicalEntropy Y ≤ topologicalEntropy X := by
  rcases hfac with ⟨φ, hcont, hcomm, hsurj⟩
  have hYne : Y.carrier.Nonempty := by
    rcases hXne with ⟨x, hx⟩
    exact ⟨(φ ⟨x, hx⟩).1, (φ ⟨x, hx⟩).2⟩
  have hsbc : IsSlidingBlockCode X Y φ :=
    (curtis_hedlund_lyndon_proof X Y φ).mp ⟨hcont, hcomm⟩
  rcases hsbc with ⟨m, a, Φ, hΦ⟩
  have hwc_le : ∀ n : ℕ, wordCount Y n ≤ wordCount X (n + (m + a)) := by
    intro n
    let g : {w : Fin (n + (m + a)) → A // IsWord X (n + (m + a)) w} → (Fin n → B) :=
      fun w k =>
        Φ ⟨fun j : Fin (m + a + 1) => w.1 ⟨k.1 + j.1, by omega⟩, by
          rcases w.2 with ⟨x, hx, hxw⟩
          refine ⟨shift (k : ℤ) x, X.mapsTo (k : ℤ) hx, fun j => ?_⟩
          have h1 := hxw ⟨k.1 + j.1, by omega⟩
          simpa [shift, Nat.cast_add] using h1⟩
    have hcov : ∀ v : {v : Fin n → B // IsWord Y n v},
        ∃ w : {w : Fin (n + (m + a)) → A // IsWord X (n + (m + a)) w}, g w = v.1 := by
      rintro ⟨v, ⟨y, hy, hyv⟩⟩
      obtain ⟨x, hxy⟩ := hsurj ⟨y, hy⟩
      let w : Fin (n + (m + a)) → A := fun t => x.1 (-(m : ℤ) + (t : ℤ))
      have hw : IsWord X (n + (m + a)) w := isWord_of_mem x.2 (-(m : ℤ)) (n + (m + a))
      refine ⟨⟨w, hw⟩, ?_⟩
      funext k
      dsimp only
      have hphix : (φ x).1 (k : ℤ) = v k := by
        rw [hxy]
        exact hyv k
      rw [← hphix, hΦ x (k : ℤ) (isWord_window x (k : ℤ) m a)]
      dsimp only [g]
      congr 1
      apply Subtype.ext
      funext j
      simp only [w]
      exact congrArg x.1 (by push_cast; ring)
    choose s hs using hcov
    have hsinj : Function.Injective s := by
      intro v₁ v₂ hEq
      apply Subtype.ext
      rw [← hs v₁, ← hs v₂, hEq]
    unfold wordCount
    exact Nat.card_le_card_of_injective s hsinj
  have htY := topological_entropy_tendsto_proof Y hYne
  have htX_shift :
      Tendsto (fun n : ℕ => Real.log (wordCount X (n + (m + a)) : ℝ) / ((n + (m + a) : ℕ) : ℝ))
        atTop (nhds (topologicalEntropy X)) :=
    (topological_entropy_tendsto_proof X hXne).comp (tendsto_add_atTop_nat (m + a))
  have htRHS :
      Tendsto (fun n : ℕ =>
        (Real.log (wordCount X (n + (m + a)) : ℝ) / ((n + (m + a) : ℕ) : ℝ)) *
          (((n + (m + a) : ℕ) : ℝ) / (n : ℝ)))
        atTop (nhds (topologicalEntropy X)) := by
    simpa [mul_one] using htX_shift.mul (tendsto_add_div_self (m + a))
  refine le_of_tendsto_of_tendsto htY htRHS ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hna_pos : (0 : ℝ) < ((n + (m + a) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n + (m + a) by omega)
  have hYpos : (0 : ℝ) < (wordCount Y n : ℝ) := by
    exact_mod_cast wordCount_pos_of_nonempty Y hYne n
  have hlog_le : Real.log (wordCount Y n : ℝ) ≤ Real.log (wordCount X (n + (m + a)) : ℝ) :=
    Real.log_le_log hYpos (by exact_mod_cast hwc_le n)
  have hmul_eq :
      (Real.log (wordCount X (n + (m + a)) : ℝ) / ((n + (m + a) : ℕ) : ℝ)) *
        (((n + (m + a) : ℕ) : ℝ) / (n : ℝ)) =
      Real.log (wordCount X (n + (m + a)) : ℝ) / (n : ℝ) := by
    field_simp [hna_pos.ne', hn_pos.ne']
  rw [hmul_eq]
  exact div_le_div_of_nonneg_right hlog_le hn_pos.le

theorem topological_entropy_factor_le_proof.{u, v} : Claim.topological_entropy_factor_le.{u, v} := by
  intro A B _ _ _ _ _ _ X Y hXne
  refine ⟨topological_entropy_factor_le_aux X Y hXne, ?_⟩
  intro hconj
  have hYne : Y.carrier.Nonempty := by
    rcases hXne with ⟨x, hx⟩
    rcases hconj with ⟨e, _⟩
    exact ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2⟩
  exact le_antisymm
    (topological_entropy_factor_le_aux Y X hYne (areConjugate_isFactor (areConjugate_symm hconj)))
    (topological_entropy_factor_le_aux X Y hXne (areConjugate_isFactor hconj))

end TruthMines.Dynamics.SymbolicDynamics
