-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba), Transcendence/Shared/ConjugateSiegel.
-- Extracted the Galois orbit arguments and updated imports and proofs for Lean 4.35.
module

public import TruthMines.Core.NumberTheory.Arith.Galois

/-! # Finite conjugate lists and the integral norm obstruction -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Shared

open Finset

variable {I : Type*}

lemma exists_galois_list [Fintype I] (x : I → qbar)
    (d : ℕ) (hd : ∏ i, (minpoly ℚ (x i)).natDegree ≤ d) :
    ∃ g : Fin d → GQ, ∀ σ : GQ, ∃ j, ∀ i, σ (x i) = g j (x i) := by
  classical
  let s i := ((minpoly ℚ (x i)).aroots qbar).toFinset
  have hmem (σ : GQ) i : σ (x i) ∈ s i :=
    Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr
      ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
        minpoly.aeval_algHom ℚ σ.toAlgHom _⟩)
  let f (σ : GQ) (i : I) : ↥(s i) := ⟨σ (x i), hmem _ _⟩
  have hc : Fintype.card ((i : I) → ↥(s i)) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_pi, Fintype.card_fin]
    refine le_trans (Finset.prod_le_prod fun i _ => ?_) hd
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let y := e ∘ f
  refine ⟨Function.invFun y, fun σ => ⟨y σ, fun i => ?_⟩⟩
  exact congrArg Subtype.val (congrFun (e.injective
    (Function.invFun_eq (f := y) ⟨σ, rfl⟩).symm) i)

lemma finite_galois_range (x : qbar) : (Set.range fun σ : GQ => σ x).Finite := by
  obtain ⟨g,hg⟩ := exists_galois_list (fun _ : Unit => x) _ le_rfl
  refine (Set.finite_range fun i => g i x).subset ?_
  rintro _ ⟨σ, rfl⟩
  obtain ⟨i,h⟩ := hg σ
  exact ⟨i, (h ()).symm⟩

lemma intCast_of_galois_fixed {x : qbar} (hx : IsIntegral ℤ x)
    (hf : ∀ σ : GQ, σ x = x) : ∃ n : ℤ, (n : qbar) = x := by
  obtain ⟨q,rfl⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed x).mpr hf)
  obtain ⟨n,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.tower_bot (algebraMap ℚ qbar).injective hx)
  exact ⟨n, by simp⟩

lemma zero_of_conjugates_small {x : qbar} (hx : IsIntegral ℤ x)
    (h : ∀ σ : GQ, ‖σ x‖ < 1) : x = 0 := by
  let S := (finite_galois_range x).toFinset
  have mem y : y ∈ S ↔ ∃ σ : GQ, σ x = y := (finite_galois_range x).mem_toFinset
  have stable (σ : GQ) (y) (hy : y ∈ S) : σ y ∈ S := by
    obtain ⟨τ, rfl⟩ := (mem y).mp hy
    exact (mem _).mpr ⟨σ * τ, rfl⟩
  by_contra hx0
  have nz y (hy : y ∈ S) : y ≠ 0 := by
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact (map_ne_zero _).mpr hx0
  have hp : IsIntegral ℤ (∏ y ∈ S, y) := IsIntegral.prod _ (by
    intro y hy
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact hx.map σ)
  have hf (σ : GQ) : σ (∏ y ∈ S, y) = ∏ y ∈ S, y := by
    rw [map_prod]
    exact Finset.prod_bij' (fun y _ => σ y) (fun y _ => σ.symm y)
      (stable _) (stable _) (fun _ _ => σ.symm_apply_apply _)
      (fun _ _ => σ.apply_symm_apply _) (fun _ _ => rfl)
  obtain ⟨n, hn⟩ := intCast_of_galois_fixed hp hf
  have hu : ‖(n : qbar)‖ < 1 := by
    rw [hn, norm_prod, ← Finset.prod_const_one (s := S)]
    refine Finset.prod_lt_prod₀ (fun y hy => norm_pos_iff.mpr (nz y hy)) ?_
      ⟨x, (mem _).mpr ⟨1, rfl⟩, h 1⟩
    intro y hy
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact (h σ).le
  change ‖qbar.val (n : qbar)‖ < 1 at hu
  rw [map_intCast, Complex.norm_intCast] at hu
  have : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hu)
  rw [this, Int.cast_zero] at hn
  exact (Finset.prod_ne_zero_iff.mpr nz) hn.symm

end TruthMines.Core.NumberTheory.Transcendence.Shared
