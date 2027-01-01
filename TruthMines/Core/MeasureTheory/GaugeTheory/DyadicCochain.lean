/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteLattice
public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.LatticeCochains
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Rational dyadic cubical interpolation on the infinite four-dimensional lattice

Tensor products of the one-dimensional vertex interpolation and edge subdivision
give the actual cubical cochain maps. The proof uses one-coordinate splitting,
including at the fine links and faces crossing a coarse-cell boundary.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

open scoped BigOperators

abbrev Bits := Fin 4 → Fin 2
abbrev Plane := Wegner.PlaneAxes
abbrev FaceZ4 := SiteZ4 × Plane

/-- Coarse coordinate and binary remainder, including negative coordinates. -/
def coarseSite (y : SiteZ4) : SiteZ4 := fun j => y j / 2

def parity (y : SiteZ4) : Bits := fun j => ⟨(y j % 2).toNat, by omega⟩

def fineSite (x : SiteZ4) (ε : Bits) : SiteZ4 :=
  fun j => 2 * x j + (ε j : ℕ)

def addBits (x : SiteZ4) (δ : Bits) : SiteZ4 :=
  fun j => x j + (δ j : ℕ)

@[simp] theorem coarseSite_fineSite (x : SiteZ4) (ε : Bits) :
    coarseSite (fineSite x ε) = x := by
  funext j
  have h := (ε j).isLt
  simp only [coarseSite, fineSite]
  omega

@[simp] theorem parity_fineSite (x : SiteZ4) (ε : Bits) :
    parity (fineSite x ε) = ε := by
  funext j
  apply Fin.ext
  have h := (ε j).isLt
  simp only [parity, fineSite]
  omega

theorem fineSite_coarse_parity (y : SiteZ4) :
    fineSite (coarseSite y) (parity y) = y := by
  funext j
  simp only [fineSite, coarseSite, parity]
  omega

theorem fineSite_shift_zero (x : SiteZ4) (ε : Bits) (i : Fin 4) (hi : ε i = 0) :
    shiftSiteZ4 (fineSite x ε) i = fineSite x (Function.update ε i 1) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [shiftSiteZ4, fineSite, hi]
  · simp [shiftSiteZ4, fineSite, Function.update_of_ne h]

theorem fineSite_shift_one (x : SiteZ4) (ε : Bits) (i : Fin 4) (hi : ε i = 1) :
    shiftSiteZ4 (fineSite x ε) i =
      fineSite (shiftSiteZ4 x i) (Function.update ε i 0) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [shiftSiteZ4, fineSite, hi]
    ring
  · simp [shiftSiteZ4, fineSite, Function.update_of_ne h]

/-- One-dimensional interpolation at a fine vertex. -/
def vertexWeight (e d : Fin 2) : ℚ :=
  if e = 0 then (if d = 0 then 1 else 0) else 1/2

/-- A component carrying the axis is subdivided into two half-edges;
transverse axes use vertex interpolation. -/
def axisWeight (J : Finset (Fin 4)) (ε : Bits) (i : Fin 4) (d : Fin 2) : ℚ :=
  if i ∈ J then (if d = 0 then 1/2 else 0) else vertexWeight (ε i) d

def weight (J : Finset (Fin 4)) (ε δ : Bits) : ℚ :=
  ∏ i, axisWeight J ε i (δ i)

theorem weight_nonneg (J : Finset (Fin 4)) (ε δ : Bits) : 0 ≤ weight J ε δ := by
  unfold weight
  apply Finset.prod_nonneg
  intro i _
  unfold axisWeight vertexWeight
  split <;> split <;> norm_num
  split <;> norm_num

theorem axisWeight_sum (J : Finset (Fin 4)) (ε : Bits) (i : Fin 4) :
    (∑ d, axisWeight J ε i d) = if i ∈ J then 1/2 else 1 := by
  rw [Fin.sum_univ_two]
  by_cases h : i ∈ J <;> by_cases he : ε i = 0 <;>
    norm_num [axisWeight, vertexWeight, h, he]

theorem weight_sum (J : Finset (Fin 4)) (ε : Bits) :
    (∑ δ, weight J ε δ) = (1/2 : ℚ) ^ J.card := by
  rw [show (∑ δ, weight J ε δ) =
      ∏ i, ∑ d : Fin 2, axisWeight J ε i d from
    (Fintype.prod_sum (fun i d => axisWeight J ε i d)).symm]
  simp only [axisWeight_sum]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
    (p := fun i : Fin 4 => i ∈ J) (f := fun i => if i ∈ J then (1/2 : ℚ) else 1)]
  have he : Finset.filter (fun i : Fin 4 => i ∈ J) Finset.univ = J := by ext; simp
  rw [he]
  have hpos : (∏ i ∈ J, if i ∈ J then (1/2 : ℚ) else 1) =
      (1/2 : ℚ) ^ J.card := by
    rw [show (∏ i ∈ J, if i ∈ J then (1/2 : ℚ) else 1) =
        ∏ _i ∈ J, (1/2 : ℚ) from Finset.prod_congr rfl (fun i hi => ite_eq_left hi)]
    simp
  have hneg : (∏ i ∈ Finset.univ.filter (fun i : Fin 4 => i ∉ J),
      if i ∈ J then (1/2 : ℚ) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    exact ite_eq_right ((Finset.mem_filter.mp hi).2)
  rw [hpos,hneg,mul_one]

/-- Exact finite stencil within one coarse cell. -/
def cellInterp (J : Finset (Fin 4)) (ε : Bits) (f : SiteZ4 → ℚ)
    (x : SiteZ4) : ℚ :=
  ∑ δ, weight J ε δ * f (addBits x δ)

/-- The same map globally, using Euclidean integer quotient and remainder. -/
def interp (J : Finset (Fin 4)) (f : SiteZ4 → ℚ) (y : SiteZ4) : ℚ :=
  cellInterp J (parity y) f (coarseSite y)

@[simp] theorem interp_fineSite (J : Finset (Fin 4)) (f : SiteZ4 → ℚ)
    (x : SiteZ4) (ε : Bits) :
    interp J f (fineSite x ε) = cellInterp J ε f x := by
  simp [interp]

theorem interp_sub (J : Finset (Fin 4)) (f g : SiteZ4 → ℚ) :
    interp J (fun x => f x - g x) =
      fun y => interp J f y - interp J g y := by
  funext y
  simp [interp, cellInterp, mul_sub, Finset.sum_sub_distrib]

/-- A single coordinate's difference without a continuum approximation. -/
def axisDiff (i : Fin 4) (f : SiteZ4 → ℚ) (x : SiteZ4) : ℚ :=
  f (shiftSiteZ4 x i) - f x

private abbrev OtherBits (i : Fin 4) := {j : Fin 4 // j ≠ i} → Fin 2

private def slice (i : Fin 4) (u : OtherBits i) (b : Fin 2) : Bits :=
  (Equiv.funSplitAt i (Fin 2)).symm (b,u)

@[local simp] private theorem slice_same (i : Fin 4) (u : OtherBits i) (b : Fin 2) :
    slice i u b i = b := by
  simp [slice, Equiv.funSplitAt_symm_apply]

private theorem slice_other (i : Fin 4) (u : OtherBits i) (b : Fin 2) (j : Fin 4)
    (h : j ≠ i) : slice i u b j = u ⟨j,h⟩ := by
  simp [slice, Equiv.funSplitAt_symm_apply, h]

private theorem shift_addSlice (x : SiteZ4) (i : Fin 4) (u : OtherBits i) :
    shiftSiteZ4 (addBits x (slice i u 0)) i = addBits x (slice i u 1) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [shiftSiteZ4, addBits]
  · simp [shiftSiteZ4, addBits, slice_other, h]

private theorem addSlice_shift (x : SiteZ4) (i : Fin 4) (u : OtherBits i) :
    addBits (shiftSiteZ4 x i) (slice i u 0) = addBits x (slice i u 1) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [shiftSiteZ4, addBits]
  · simp [shiftSiteZ4, addBits, slice_other, h]

private def transverseWeight (J : Finset (Fin 4)) (ε : Bits) (i : Fin 4)
    (u : OtherBits i) : ℚ :=
  ∏ j ∈ Finset.univ.erase i, axisWeight J ε j (slice i u 0 j)

private theorem weight_slice (J : Finset (Fin 4)) (ε : Bits) (i : Fin 4)
    (u : OtherBits i) (b : Fin 2) :
    weight J ε (slice i u b) = axisWeight J ε i b * transverseWeight J ε i u := by
  unfold weight transverseWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), slice_same]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have h := (Finset.mem_erase.mp hj).1
  rw [slice_other i u b j h, slice_other i u 0 j h]

private theorem transverse_update (J : Finset (Fin 4)) (ε : Bits) (i : Fin 4)
    (u : OtherBits i) (b : Fin 2) :
    transverseWeight J (Function.update ε i b) i u = transverseWeight J ε i u := by
  apply Finset.prod_congr rfl
  intro j hj
  have h := (Finset.mem_erase.mp hj).1
  simp [axisWeight, Function.update_of_ne h, vertexWeight]

private theorem transverse_insert (J : Finset (Fin 4)) (ε : Bits) (i : Fin 4)
    (u : OtherBits i) :
    transverseWeight (insert i J) ε i u = transverseWeight J ε i u := by
  apply Finset.prod_congr rfl
  intro j hj
  have h := (Finset.mem_erase.mp hj).1
  simp [axisWeight, h]

private theorem cellInterp_slice (J : Finset (Fin 4)) (ε : Bits)
    (f : SiteZ4 → ℚ) (x : SiteZ4) (i : Fin 4) :
    cellInterp J ε f x =
      ∑ u : OtherBits i, transverseWeight J ε i u *
        (axisWeight J ε i 0 * f (addBits x (slice i u 0)) +
          axisWeight J ε i 1 * f (addBits x (slice i u 1))) := by
  unfold cellInterp
  calc
    _ = ∑ p : Fin 2 × OtherBits i,
        weight J ε (slice i p.2 p.1) * f (addBits x (slice i p.2 p.1)) := by
      apply Fintype.sum_equiv (Equiv.funSplitAt i (Fin 2))
      intro δ
      change _ = weight J ε ((Equiv.funSplitAt i (Fin 2)).symm
        ((Equiv.funSplitAt i (Fin 2)) δ)) * f (addBits x
        ((Equiv.funSplitAt i (Fin 2)).symm ((Equiv.funSplitAt i (Fin 2)) δ)))
      rw [Equiv.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro u _
      rw [Fin.sum_univ_two, weight_slice, weight_slice]
      ring

/-- The tensor factor transverse to a new axis is unchanged, while a
difference of the linear interpolant equals the half-edge difference.
Both parities, including crossing a coarse-cell face, are included. -/
theorem axisDiff_interp (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∉ J)
    (f : SiteZ4 → ℚ) (y : SiteZ4) :
    axisDiff i (interp J f) y = interp (insert i J) (axisDiff i f) y := by
  obtain ⟨x, ε, rfl⟩ : ∃ x ε, fineSite x ε = y :=
    ⟨coarseSite y, parity y, fineSite_coarse_parity y⟩
  unfold axisDiff
  by_cases h : ε i = 0
  · rw [fineSite_shift_zero x ε i h]
    simp only [interp_fineSite, cellInterp_slice (i := i),
      transverse_update, transverse_insert, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    simp [axisWeight, hi, vertexWeight, h, shift_addSlice]
    ring
  · have h' : ε i = 1 := by
      apply Fin.ext
      have hb := (ε i).isLt
      have hh : (ε i).val ≠ 0 := fun hv => h (Fin.ext hv)
      omega
    rw [fineSite_shift_one x ε i h']
    simp only [interp_fineSite, cellInterp_slice (i := i),
      transverse_update, transverse_insert, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    simp [axisWeight, hi, vertexWeight, h, addSlice_shift, shift_addSlice]
    ring

/-- Cubical exterior differential on 0-cochains. -/
def d₀ (f : SiteZ4 → ℚ) : LinkField ℚ :=
  fun p => axisDiff p.2 f p.1

/-- Cubical exterior differential on 1-cochains, with positive orientation. -/
def d₁ (a : LinkField ℚ) : FaceZ4 → ℚ :=
  fun p =>
    axisDiff p.2.val.1 (fun x => a (x,p.2.val.2)) p.1 -
    axisDiff p.2.val.2 (fun x => a (x,p.2.val.1)) p.1

def I₀ (f : SiteZ4 → ℚ) : SiteZ4 → ℚ := interp ∅ f

def I₁ (a : LinkField ℚ) : LinkField ℚ :=
  fun p => interp {p.2} (fun x => a (x,p.2)) p.1

def I₂ (F : FaceZ4 → ℚ) : FaceZ4 → ℚ :=
  fun p => interp {p.2.val.1,p.2.val.2} (fun x => F (x,p.2)) p.1

def R₀ (f : SiteZ4 → ℚ) : SiteZ4 → ℚ :=
  fun x => f (fineSite x 0)

theorem R₀_I₀ (f : SiteZ4 → ℚ) : R₀ (I₀ f) = f := by
  funext x
  simp only [R₀, I₀, interp_fineSite, cellInterp]
  rw [Finset.sum_eq_single (0 : Bits)]
  · have he : addBits x 0 = x := by funext j; simp [addBits]
    simp [he, weight, axisWeight, vertexWeight]
  · intro δ _ hδ
    obtain ⟨i,hi⟩ : ∃ i, δ i ≠ 0 := by
      by_contra! hh
      exact hδ (funext hh)
    have hw : weight ∅ 0 δ = 0 := by
      unfold weight
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [axisWeight, vertexWeight, hi]
    simp [hw]
  · simp

theorem d₀_I₀ (f : SiteZ4 → ℚ) : d₀ (I₀ f) = I₁ (d₀ f) := by
  funext p
  rcases p with ⟨x,i⟩
  exact axisDiff_interp ∅ i (by simp) f x

theorem d₁_I₁ (a : LinkField ℚ) : d₁ (I₁ a) = I₂ (d₁ a) := by
  funext p
  rcases p with ⟨x, ⟨⟨i,j⟩, hij⟩⟩
  change axisDiff i (interp {j} (fun z => a (z,j))) x -
    axisDiff j (interp {i} (fun z => a (z,i))) x =
      interp {i,j} (fun z => axisDiff i (fun t => a (t,j)) z -
        axisDiff j (fun t => a (t,i)) z) x
  rw [axisDiff_interp _ _ (by simp [ne_of_lt hij]),
    axisDiff_interp _ _ (by simp [ne_of_gt hij]), interp_sub]
  rw [show ({j,i} : Finset (Fin 4)) = {i,j} by ext k; simp [or_comm]]

/-- Sharp uniform norm bound for any component of the tensor interpolant. -/
theorem interp_abs_le (J : Finset (Fin 4)) (f : SiteZ4 → ℚ) (C : ℚ)
    (h : ∀ x, |f x| ≤ C) (y : SiteZ4) :
    |interp J f y| ≤ (1/2 : ℚ) ^ J.card * C := by
  unfold interp cellInterp
  calc
    _ ≤ ∑ δ, |weight J (parity y) δ * f (addBits (coarseSite y) δ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ δ, weight J (parity y) δ * C := by
      apply Finset.sum_le_sum
      intro δ _
      rw [abs_mul, abs_of_nonneg (weight_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (h _) (weight_nonneg _ _ _)
    _ = _ := by rw [← Finset.sum_mul, weight_sum]

theorem I₁_abs_le (a : LinkField ℚ) (C : ℚ) (h : ∀ p, |a p| ≤ C)
    (p : LinkZ4) : |I₁ a p| ≤ C/2 := by
  simpa [I₁, div_eq_mul_inv, mul_comm] using
    interp_abs_le {p.2} (fun x => a (x,p.2)) C (fun x => h (x,p.2)) p.1

theorem I₂_abs_le (F : FaceZ4 → ℚ) (C : ℚ) (h : ∀ p, |F p| ≤ C)
    (p : FaceZ4) : |I₂ F p| ≤ C/4 := by
  have he : ({p.2.val.1,p.2.val.2} : Finset (Fin 4)).card = 2 := by
    simp [ne_of_lt p.2.property]
  have hh := interp_abs_le {p.2.val.1,p.2.val.2} (fun x => F (x,p.2)) C
    (fun x => h (x,p.2)) p.1
  rw [he] at hh
  norm_num [I₂, div_eq_mul_inv, mul_comm] at hh ⊢
  exact hh

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
