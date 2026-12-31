/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.EuclideanHorizonJetInduction

/-!
# All-order generator flatness of actual affine parallel transport

The first-order radial system transfers the generator jet order
from its connection coefficients to its actual solution. Every
tangential derivative is retained by the canonical full-list
horizon jet API; induction in the transverse order suffices.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Finset Matrix Filter
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian

/-- A constant initial frame and all-order generator-flat connection
coefficients force every transported component to have all generator
jets zero at radius zero. -/
theorem radialLinearTransport_flat_all {ι : Type*} [Fintype ι]
    {V:Set Vec5} (hV:IsOpen V) {C:ι→ι→Vec5→ℝ} {F:ι→Vec5→ℝ}
    (hF:∀ i,ContDiffOn ℝ ∞ (F i) V)
    (hC:∀ m:ℕ,∀ i j,IsUFlatUpTo V m (C i j))
    (a:ι→ℝ) (hinit:∀ z∈V,z 1=0→∀ i,F i z=a i)
    (hODE:∀ z∈V,∀ i,pderiv5 1 (F i) z=∑ j,C i j z*F j z) :
    ∀ m:ℕ,∀ i,IsUFlatUpTo V m (F i) := by
  intro m
  induction m with
  | zero =>
    intro i
    refine ⟨hF i,isHorFlatUpTo_of_replicate5 hV
      (contDiffOn_pderiv5_of_isOpen hV (hF i) 0) ?_⟩
    intro k hk z hz hr
    have he:k=0 := by omega
    subst k
    change pderiv5 0 (F i) z=0
    exact pderiv5_eq_zero_of_horizon_const hV (hF i)
      (fun w hw hw0=>hinit w hw hw0 i) hz hr (by decide)
  | succ m ih =>
    intro i
    have hp : IsUFlatUpTo V m (pderiv5 1 (F i)) :=
      (IsUFlatUpTo.sum Finset.univ hV fun j _=>(hC m i j).mul hV (ih j)).congr_on hV
        (fun z hz=>(hODE z hz i).symm)
    refine ⟨hF i,isHorFlatUpTo_of_replicate5 hV
      (contDiffOn_pderiv5_of_isOpen hV (hF i) 0) ?_⟩
    intro k hk z hz hr
    by_cases hk' : k≤m
    · exact (ih i).2.2 (List.replicate k 1) (by simp [hk']) z hz hr
    have he:k=m+1:=by omega
    subst k
    let L:=List.replicate m (1:Fin 5)
    have hperm : ((List.replicate (m+1) (1:Fin 5))++[0]).Perm (L++[0,1]) := by
      change ([1]++L++[0]).Perm (L++[0,1])
      have hh : ([(1:Fin 5)]++(L++[0])).Perm ((L++[0])++[1]) := List.perm_append_comm
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    calc
      iterPderiv5 (List.replicate (m+1) 1) (pderiv5 0 (F i)) z =
        iterPderiv5 (List.replicate (m+1) 1++[0]) (F i) z := by
          rw [iterPderiv5_append]; rfl
      _ = iterPderiv5 (L++[0,1]) (F i) z := iterPderiv5_perm hV (hF i) hperm hz
      _ = iterPderiv5 L (pderiv5 0 (pderiv5 1 (F i))) z := by
        rw [iterPderiv5_append]; rfl
      _ = 0 := hp.2.2 L (by simp [L]) z hz hr

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
