/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Absolute
public import TruthMines.Results.TripleProductBasic.EnergySeries

/-!
# Spectral fibers and their order bounds
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Canonical

/-!
## Finite fibers of the radial parameter and the three highest weights
-/

section

/-- The two short rows in each highest weight and the exponents
of the three singleton parameters after eliminating the pair parameters. -/
public structure Label where
  u : Orders
  tail : Orders
  k : Levels

@[expose] public def label (x : Base) : Label where
  u i := x.T i - x.a i
  tail i := x.a i + x.b i
  k i := x.κ i + 2 * (x.T i : ℤ) - size x.T

@[expose] public def frequency (x : Base) (p : ℤ) := p + size x.T
@[expose] public def orderAt (x : Base) (n : ℤ) := n - size x.T
@[expose] public def degreeAt (x : Base) (p : ℤ) := 2*p + x.mass

@[expose] public def heightIndex (s : Label) : ℤ := ∑ i, (s.k i + s.u i + s.tail i)

variable {x y : Base} {p : ℤ}

public lemma height_formula (hi : x.integral) :
    heightIndex (label x) = (size x.κ : ℤ) + size x.b := by
  have hu (i) : (x.T i - x.a i : ℕ) + x.a i = x.T i :=
    Nat.sub_add_cancel (by have := hi i; omega)
  simp only [heightIndex,label,size,Fin.sum_univ_three,Nat.cast_add]
  have := hu 0
  have := hu 1
  have := hu 2
  omega

public lemma size_between (hi : x.integral) :
    size (label x).u ≤ size x.T ∧ size x.T ≤ 2 * size (label x).u := by
  constructor
  · exact sum_le_sum fun i _ => Nat.sub_le _ _
  · rw [size,size,mul_sum]
    apply sum_le_sum
    intro i _
    change x.T i ≤ 2 * (x.T i - x.a i)
    have := hi i
    omega

public lemma sum_singleton (x : Base) :
    ∑ i, (label x).k i = (size x.κ : ℤ) - size x.T := by
  simp only [label,size,Fin.sum_univ_three,Nat.cast_add]
  ring

public lemma mass_le (hi : x.integral) (hj : y.integral) (h : label x = label y) :
    x.mass ≤ 3 * y.mass := by
  have h1 := sum_singleton x
  have h2 := sum_singleton y
  have h3 := size_between hi
  have h4 := size_between hj
  rw [h] at h1 h3
  rw [Base.mass_eq,Base.mass_eq]
  omega

public lemma charge_bound (hi : x.integral) (hd : x.dominant p) :
    (x.mass : ℤ) ≤ 3 * degreeAt x p := by
  have ht (i) : 0 ≤ 2*p + 2 * (x.κ i : ℤ) + x.T i := by
    have := hi i
    have := hd i
    omega
  rw [degreeAt,Base.mass_eq]
  simp only [size,Fin.sum_univ_three,Nat.cast_add]
  have := ht 0
  have := ht 1
  have := ht 2
  omega

end

/-!
## Finite lists for the two stages of coefficient extraction
-/

section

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

end

/-!
## The common lower radius and the upper radius of an integral chart
-/

section

@[expose] public def lower (s : Label) : ℤ :=
  univ.sup' univ_nonempty fun i => 2 * (s.u i : ℤ) + s.tail i - s.k i

@[expose] public def upperBound (x : Base) : ℤ :=
  max (size x.T : ℤ) (univ.sup' univ_nonempty fun i =>
    (size x.T : ℤ) + x.b i - x.κ i)

variable {x : Base} {n p : ℤ}

public lemma upper_iff : upperBound x ≤ n ↔
    (size x.T : ℤ) ≤ n ∧ ∀ i, (size x.T : ℤ) + x.b i - x.κ i ≤ n := by
  simp only [upperBound,max_le_iff,sup'_le_iff,mem_univ,true_implies]

public lemma lower_iff (hi : x.integral) : lower (label x) ≤ n ↔
    ∀ i, (size x.T : ℤ) + x.b i - x.a i - x.κ i ≤ n := by
  simp only [lower,label,sup'_le_iff,mem_univ,true_implies]
  exact forall_congr' fun i => by have := hi i; omega

public lemma dominant_iff (hi : x.integral) :
    x.dominant p ↔ lower (label x) ≤ frequency x p := by
  rw [lower_iff hi,Base.dominant,frequency]
  exact forall_congr' fun i => by omega

public lemma dominant_order (hi : x.integral) :
    x.dominant (orderAt x n) ↔ lower (label x) ≤ n := by
  rw [dominant_iff hi,frequency,orderAt,sub_add_cancel]

public lemma lower_le (hi : x.integral) : lower (label x) ≤ upperBound x := by
  rw [lower_iff hi]
  intro i
  have := (upper_iff (x := x)).mp le_rfl |>.2 i
  omega

public lemma lower_bound (hi : x.integral) : -(x.mass : ℤ) ≤ lower (label x) := by
  have h := (lower_iff hi).mp le_rfl 0
  have ha : x.a 0 ≤ size x.T := by
    have h₁ : x.T 0 ≤ size x.T := single_le_sum (f := x.T)
      (fun i _ => Nat.zero_le _) (mem_univ _)
    have := hi 0
    omega
  have hk := (entries hi 0).2.1
  omega

public lemma upper_bound (hi : x.integral) : upperBound x ≤ 2 * (x.mass : ℤ) := by
  have hs : size x.T ≤ x.mass := by rw [Base.mass_eq]; omega
  exact upper_iff.mpr ⟨by omega,fun i => by have := (entries hi i).2.2.2; omega⟩

public lemma span_bound (hi : x.integral) {e : ℤ} (he : lower (label x) ≤ e) :
    upperBound x - e ≤ 3 * (x.mass : ℤ) := by
  have := upper_bound hi
  have := lower_bound hi
  omega

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
