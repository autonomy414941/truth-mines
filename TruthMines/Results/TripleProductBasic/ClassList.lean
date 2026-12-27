/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SpectralFibers

/-!
# Finite lists for the two stages of coefficient extraction
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

variable {x : Base} {p : ℤ}

/-- An integral index is bounded in all twelve coordinates by its mass. -/
public lemma finite_mass (n : ℕ) : Set.Finite {x : Base | x.integral ∧ x.mass ≤ n} := by
  let a : Finset Orders := Fintype.piFinset fun _ : B => range (n+1)
  let S : Finset Base := ((a ×ˢ a) ×ˢ (a ×ˢ a)).image fun t => ⟨t.1.1,t.1.2,t.2.1,t.2.2⟩
  apply S.finite_toSet.subset
  rintro y ⟨hi,hb⟩
  have h (u : Orders) (hu : ∀ i, u i ≤ y.mass) : u ∈ a :=
    Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le ((hu i).trans hb))
  exact mem_image.mpr ⟨((y.T,y.κ),(y.a,y.b)),mem_product.mpr
    ⟨mem_product.mpr ⟨h _ fun i => (entries hi i).1,h _ fun i => (entries hi i).2.1⟩,
      mem_product.mpr ⟨h _ fun i => (entries hi i).2.2.1,h _ fun i => (entries hi i).2.2.2⟩⟩,rfl⟩

public lemma finite_class (s : Label) : Set.Finite {x : Base | x.integral ∧ label x = s} := by
  by_cases h : ∃ y, Base.integral y ∧ label y = s
  · obtain ⟨y,hy,rfl⟩ := h
    exact (finite_mass (3*y.mass)).subset fun _ hx => ⟨hx.1,mass_le hx.1 hy hx.2⟩
  · exact Set.finite_empty.subset fun y hy => (h ⟨y,hy⟩).elim

@[expose] public def members (s : Label) : Finset Base := (finite_class s).toFinset

public lemma mem_members {s : Label} : x ∈ members s ↔ x.integral ∧ label x = s :=
  Set.Finite.mem_toFinset _

public lemma finite_degree (w : ℤ) :
    Set.Finite {t : Base × ℤ | t.1.integral ∧ t.1.dominant t.2 ∧ degreeAt t.1 t.2 = w} := by
  apply ((finite_mass (3*w).toNat).image fun x => (x,(w - x.mass)/2)).subset
  rintro ⟨x,p⟩ ⟨hi,hd,rfl⟩
  have hm : (x.mass : ℤ) ≤ 3 * degreeAt x p := charge_bound hi hd
  refine ⟨x,⟨hi,by change x.mass ≤ (3*degreeAt x p).toNat; omega⟩,Prod.ext rfl ?_⟩
  change (degreeAt x p - x.mass)/2 = p
  rw [degreeAt]
  omega

@[expose] public def blockAt (w : ℤ) : Finset (Base × ℤ) := (finite_degree w).toFinset

public lemma mem_block {t : Base × ℤ} {w : ℤ} : t ∈ blockAt w ↔
    t.1.integral ∧ t.1.dominant t.2 ∧ degreeAt t.1 t.2 = w :=
  Set.Finite.mem_toFinset _

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
