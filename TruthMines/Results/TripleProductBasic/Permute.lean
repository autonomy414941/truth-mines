/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Section

/-!
# Permutation of the blocks and of all Euler factors
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

public abbrev Perm := Equiv.Perm B

variable (s : Perm)

@[expose] public def Base.permute (x : Base) : Base :=
  ⟨x.T ∘ s, x.κ ∘ s, x.a ∘ s, x.b ∘ s⟩

@[expose] public def Weights.permute (A : Weights) : Weights :=
  ⟨A.standard ∘ s,A.rankin ∘ s,fun i => A.small (s i),fun i => A.bounded (s i)⟩

@[expose] public def Parameters.permute (P : Parameters) : Parameters :=
  ⟨P.X,P.Y ∘ s,P.D ∘ s⟩

public lemma Base.permute_mass (x : Base) : (x.permute s).mass = x.mass :=
  Equiv.sum_comp s (fun i => x.κ i + x.T i)

public lemma permute_joint (x : Base) (w : Angles v) (y : Triple v) (d : LocalField v) :
    joint v (x.permute s) (w ∘ s) (y ∘ s) d = joint v x w y d :=
  congrArg (d + ·) (Equiv.sum_comp s fun i => fiber v x w i * y i)

public lemma permute_gauge (x : Base) (y : Triple v) :
    gauge v (x.permute s) (y ∘ s) = gauge v x y := by
  rw [gauge,Base.permute_mass,gauge]
  exact congrArg ((x.mass : ℤ) + ·) (Equiv.sum_comp s fun i =>
    (2 * (x.a i : ℤ) + 4 * x.b i - width v x y i))

public lemma Parameters.permute_Z (P : Parameters) (S : ℂ) (i : B) :
    (P.permute s).Z S i = P.Z S (s i) := by
  simp only [Z,permute,Function.comp_apply,Equiv.prod_comp s P.Y]

public lemma Parameters.permute_cone {P : Parameters} {S : ℂ} (h : P.cone S) :
    (P.permute s).cone S := by
  obtain ⟨hx,hy,r,R,hr,hR,hD,hX,hY,hZ⟩ := h
  exact ⟨hx,fun i => hy (s i),r,R,hr,hR,fun i => hD (s i),hX,fun i => hY (s i),
    fun i => by rw [permute_Z]; exact hZ (s i)⟩

private def reindex : Cell ≃ Cell where
  toFun c := c ∘ s.symm
  invFun c := c ∘ s
  left_inv c := by ext i; simp
  right_inv c := by ext i; simp

public lemma Parameters.permute_euler (P : Parameters) (S : ℂ) (A : Weights) :
    (P.permute s).euler S (A.permute s) = P.euler S A := by
  unfold euler
  congr 1
  · congr 1
    · let F (c : Cell) := (1 - P.X * ∏ i, P.D i (c i))⁻¹
      refine Eq.trans ?_ ((reindex s).prod_comp F)
      apply prod_congr rfl
      intro c _
      have he := Equiv.prod_comp s fun i => P.D i ((reindex s c) i)
      unfold F
      rw [← he]
      simp only [reindex,Equiv.coe_fn_mk,Function.comp_apply,Equiv.symm_apply_apply]
      rfl
    · exact Equiv.prod_comp s fun i => ∏ a, (1 - P.Y i * A.standard i * P.D i a)⁻¹
  · simp_rw [permute_Z]
    exact Equiv.prod_comp s fun i => ∏ a, (1 - P.Z S i * A.rankin i * P.exterior i a)⁻¹

end TruthMines.Results.TripleProductBasic
