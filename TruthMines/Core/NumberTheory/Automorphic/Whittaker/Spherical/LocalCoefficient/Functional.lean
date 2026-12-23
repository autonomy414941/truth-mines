/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.RootExpansion
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Standard
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UnipotentLevels
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.InversionHaarProduct
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.Conductor
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.RootIntegration
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.Support
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.RadialCalibration
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.StableJacquet

/-! # The simple-root local functional equation

The genuine Bruhat coordinate split, volume-one cutoff, compact seed vector, and scalar local coefficient give the same normalized Whittaker functional on both sides.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open Arith Intertwining

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)

section SimpleCell

open Matrix

open LinearAlgebra.GeneralLinear Arith Intertwining Intertwining.Smooth Whittaker.Genericity

section Algebra

variable {F : Type*} [Field F] {n : ℕ}

private theorem perm_conj_transvection (w : Equiv.Perm (Fin n))
    {i j : Fin n} (h : i ≠ j) (x : F) :
    Gn.perm F w * GeneralLinearGroup.transvection i j h x * (Gn.perm F w)⁻¹ =
      GeneralLinearGroup.transvection (w i) (w j) (fun he => h (w.injective he)) x := by
  apply Units.ext
  ext a b
  rw [Gn.perm_mul_mul_inv]
  change Matrix.transvection i j x (w.symm a) (w.symm b) = Matrix.transvection (w i) (w j) x a b
  have h0 : w.symm a = w.symm b ↔ a = b := w.symm.injective.eq_iff
  have h1 : i = w.symm a ↔ w i = a := by
    rw [← w.injective.eq_iff, w.apply_symm_apply]
  have h2 : j = w.symm b ↔ w j = b := by
    rw [← w.injective.eq_iff, w.apply_symm_apply]
  simp only [Matrix.transvection,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,h0,h1,h2]

theorem rev_simple_root {i j : Fin n} (h : IsSimpleRoot i j) :
    IsSimpleRoot (Fin.rev j) (Fin.rev i) := by
  change i.val+1=j.val at h
  change (Fin.rev j).val+1=(Fin.rev i).val
  simp only [Fin.val_rev]
  omega

private theorem lower_mul_longest {i j : Fin n} (h : IsSimpleRoot i j) (x : F) :
    GeneralLinearGroup.transvection j i h.lt.ne' x * Gn.perm F Fin.revPerm =
      Gn.perm F Fin.revPerm * (upperUnipotentRoot (rev_simple_root h).lt x).val := by
  let w := (Fin.revPerm (n := n))
  let P := Gn.perm F w
  have hc : P * (upperUnipotentRoot (rev_simple_root h).lt x).val * P⁻¹ =
      GeneralLinearGroup.transvection j i h.lt.ne' x := by
    change P * GeneralLinearGroup.transvection (Fin.rev j) (Fin.rev i)
      (rev_simple_root h).lt.ne x * P⁻¹ = _
    exact (perm_conj_transvection w (rev_simple_root h).lt.ne x).trans (by
      congr 1 <;> simp [w])
  calc
    _ = (P * (upperUnipotentRoot (rev_simple_root h).lt x).val * P⁻¹) * P :=
      congrArg (fun g => g*P) hc.symm
    _ = _ := by dsimp [P,w]; group

private theorem upperUnipotentRoot_val_mul {i j : Fin n} (h : i < j) (x y : F) :
    (upperUnipotentRoot h x).val * (upperUnipotentRoot h y).val =
      (upperUnipotentRoot h (x+y)).val := by
  apply Units.ext
  change Matrix.transvection i j x * Matrix.transvection i j y = Matrix.transvection i j (x+y)
  exact Matrix.transvection_mul_transvection_same i j h.ne x y

end Algebra

variable (α : Fin n → ℂˣ)
local notation "Gv" => FinitePlaceGL n v
local notation "Vπ" => UnramifiedPrincipalSeriesSpace v α
local notation "w₀" => Gn.perm Fv (Fin.revPerm (n := n))

/-- The simple-root shift in longest-cell coordinates. -/
theorem fullSimpleKernel_longest_chart {i j : Fin n} (h : IsSimpleRoot i j)
    (f : Vπ) (z : Gv) (t : Fv) (x : Fvˣ) :
    fullSimpleKernel v α h f (w₀*(upperUnipotentRoot (rev_simple_root h).lt t).val*z) x =
     ((v.asIdeal.absNorm : ℂ)^v.ord x * ((α i : ℂ)/α j)^(-v.ord x)) *
       f.val.val (w₀*(upperUnipotentRoot (rev_simple_root h).lt (x.val⁻¹+t)).val*z) := by
  unfold fullSimpleKernel
  rw [fullSimpleKernel_nonintegral_factor v α h f]
  congr 2
  apply congrArg f.val.val
  let N := fun t : Fv => (upperUnipotentRoot (rev_simple_root h).lt t).val
  let T := GeneralLinearGroup.transvection j i h.lt.ne' x.val⁻¹
  have hT : T*w₀ = w₀*N x.val⁻¹ := lower_mul_longest h x.val⁻¹
  change T * (w₀*N t*z) = w₀*N (x.val⁻¹+t)*z
  calc
    _ = (T*w₀)*N t*z := by group
    _ = w₀*(N x.val⁻¹*N t)*z := by rw [hT,mul_assoc w₀]
    _ = _ := by rw [upperUnipotentRoot_val_mul]

end SimpleCell

section LongestSplit

open Matrix MeasureTheory MeasureTheory.Measure Topology

open LinearAlgebra.GeneralLinear Arith Intertwining Intertwining.Smooth Whittaker.Genericity
open Whittaker.HaarIntegral Whittaker.Witness

variable (α : Fin n → ℂˣ)
local notation "Gv" => FinitePlaceGL n v
local notation "Vπ" => UnramifiedPrincipalSeriesSpace v α
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "w₀" => Gn.perm Fv L
local notation "O" => Place.subring (Place.fin v)

def removeSimple (i j : Fin n) : Equiv.Perm (Fin n) := Equiv.swap i j * L

theorem removeSimple_mul (i j : Fin n) : Equiv.swap i j * removeSimple i j = L := by
  rw [removeSimple, ← mul_assoc, Equiv.swap_mul_self, one_mul]

theorem removeSimple_ascent {i j : Fin n} (h : IsSimpleRoot i j) :
    (removeSimple i j).symm i < (removeSimple i j).symm j := by
  have he (x : Fin n) : (removeSimple i j).symm x = Fin.rev (Equiv.swap i j x) := by
    change ((Equiv.swap i j * L)⁻¹) x = _
    rw [_root_.mul_inv_rev,Equiv.Perm.mul_apply]
    change (Fin.revPerm (n := n)).symm ((Equiv.swap i j).symm x) = _
    rw [Fin.revPerm_symm,Equiv.symm_swap]
    rfl
  rw [he,he,Equiv.swap_apply_left,Equiv.swap_apply_right]
  simpa only [Fin.rev_lt_rev] using h.lt

def inversionChange {w w' : Equiv.Perm (Fin n)} (h : w = w') :
    inversionUnipotent Fv w ≃ₜ inversionUnipotent Fv w' := by
  subst w'
  exact Homeomorph.refl _

private theorem inversionChange_val {w w' : Equiv.Perm (Fin n)} (h : w=w')
    (x : inversionUnipotent Fv w) : (inversionChange v h x).val = x.val := by
  subst w'
  rfl

private theorem inversionChange_integral {w w' : Equiv.Perm (Fin n)} (h : w=w')
    (x : inversionUnipotent Fv w) :
    inversionChange v h x ∈ inversionUnipotentIntegers v w' ↔ x ∈ inversionUnipotentIntegers v w := by
  subst w'
  rfl

private theorem inversionChange_measurePreserving {w w' : Equiv.Perm (Fin n)} (h : w=w') :
    MeasurePreserving (inversionChange v h) (inversionUnipotentHaar v w) (inversionUnipotentHaar v w') := by
  subst w'
  exact MeasurePreserving.id _

def longSplit {i j : Fin n} (h : IsSimpleRoot i j) :
    Fv × inversionUnipotent Fv (removeSimple i j) ≃ₜ Nv :=
  (inversionSimpleSplitHomeomorph h (removeSimple i j) (removeSimple_ascent h)).trans
    (inversionChange v (removeSimple_mul i j))

theorem longSplit_measurePreserving {i j : Fin n} (h : IsSimpleRoot i j) :
    MeasurePreserving (longSplit v h)
      ((unitAdditiveHaar v).prod (inversionUnipotentHaar v (removeSimple i j)))
      (inversionUnipotentHaar v L) :=
  (inversionChange_measurePreserving v (removeSimple_mul i j)).comp
    (inversionSimpleSplit_measurePreserving v h (removeSimple i j) (removeSimple_ascent h))

theorem longSplit_integral_iff {i j : Fin n} (h : IsSimpleRoot i j)
    (t : Fv) (z : inversionUnipotent Fv (removeSimple i j)) :
    longSplit v h (t,z) ∈ inversionUnipotentIntegers v L ↔
      t ∈ O ∧ z ∈ inversionUnipotentIntegers v (removeSimple i j) := by
  unfold longSplit
  change inversionChange v (removeSimple_mul i j)
    (inversionSimpleSplitHomeomorph h (removeSimple i j) (removeSimple_ascent h) (t,z)) ∈ _ ↔ _
  rw [inversionChange_integral]
  exact inversionSimpleSplitHomeomorph_integral_iff v h (removeSimple i j) (removeSimple_ascent h) t z

def longSplitBase {i j : Fin n} (h : IsSimpleRoot i j)
    (z : inversionUnipotent Fv (removeSimple i j)) : Gv :=
  (inversionSimpleEmbedding h (removeSimple i j) (removeSimple_ascent h) z).val

theorem longSplit_val {i j : Fin n} (h : IsSimpleRoot i j)
    (t : Fv) (z : inversionUnipotent Fv (removeSimple i j)) :
    (longSplit v h (t,z)).val = longSplitBase v h z * (upperUnipotentRoot h.lt t).val := by
  unfold longSplit
  change (inversionChange v (removeSimple_mul i j) _).val = _
  rw [inversionChange_val]
  rfl

/-- Split off the final root from the common zero-coordinate representative. -/
theorem longSplit_zero_mul_root {i j : Fin n} (h : IsSimpleRoot i j)
    (t : Fv) (z : inversionUnipotent Fv (removeSimple i j)) :
    longSplit v h (t,z) = longSplit v h (0,z) * upperUnipotentRoot h.lt t := by
  apply Subtype.ext
  change (longSplit v h (t,z)).val =
    (longSplit v h (0,z)).val * (upperUnipotentRoot h.lt t).val
  rw [longSplit_val, longSplit_val]
  have hz : (upperUnipotentRoot h.lt (0 : Fv)).val = 1 := by
    apply Units.ext
    change Matrix.transvection i j (0 : Fv) = 1
    simp
  rw [hz, mul_one]

theorem longSplit_inv {i j : Fin n} (h : IsSimpleRoot i j)
    (t : Fv) (z : inversionUnipotent Fv (removeSimple i j)) :
    (longSplit v h (t,z)).val⁻¹ =
      (upperUnipotentRoot h.lt (-t)).val * (longSplitBase v h z)⁻¹ := by
  rw [longSplit_val,_root_.mul_inv_rev]
  congr 1
  let N := inversionSimpleSection (F := Fv) h (removeSimple i j) (removeSimple_ascent h)
  have hv := congrArg Subtype.val (map_inv N (Multiplicative.ofAdd t))
  exact hv.symm

open scoped Classical in
theorem simpleKernel_seed_longSplit {i j : Fin n} (h : IsSimpleRoot i j)
    (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv)) (hψ : IsConductorZero v ψ) (t : Fv)
    (z : inversionUnipotent Fv (removeSimple (Fin.rev j) (Fin.rev i))) (x : Fvˣ) :
    fullSimpleKernel v α h (seedVector v α ψ hopen).val
      (w₀*(longSplit v (rev_simple_root h) (t,z)).val⁻¹) x =
      ((v.asIdeal.absNorm : ℂ)^v.ord x * ((α i : ℂ)/α j)^(-v.ord x)) *
        (if t-x.val⁻¹ ∈ O ∧
          z ∈ inversionUnipotentIntegers v (removeSimple (Fin.rev j) (Fin.rev i))
         then (1 : ℂ) else 0) := by
  classical
  let hj := rev_simple_root h
  let b := longSplitBase v hj z
  rw [longSplit_inv v hj, ← mul_assoc,fullSimpleKernel_longest_chart v α h]
  have ha : x.val⁻¹ + -t = -(t-x.val⁻¹) := by ring
  rw [ha]
  have hg : w₀ * (upperUnipotentRoot hj.lt (-(t-x.val⁻¹))).val * (longSplitBase v hj z)⁻¹ =
      w₀*(longSplit v hj (t-x.val⁻¹,z)).val⁻¹ := by
    rw [mul_assoc,longSplit_inv v hj]
  rw [hg]
  have hseed :
      (seedVector v α ψ hopen).val.val.val
        (w₀*(longSplit v hj (t-x.val⁻¹,z)).val⁻¹) =
        (seedNeighborhood v ψ : Set Nv).indicator (fun _ => (1 : ℂ))
          (longSplit v hj (t-x.val⁻¹,z)) :=
    seedVector_value v α ψ hopen _
  rw [hseed]
  have hm : longSplit v hj (t-x.val⁻¹,z) ∈ seedNeighborhood v ψ ↔
      t-x.val⁻¹ ∈ O ∧ z ∈ inversionUnipotentIntegers v (removeSimple (Fin.rev j) (Fin.rev i)) := by
    refine ⟨fun hu => (longSplit_integral_iff v hj _ _).mp hu.1,?_⟩
    intro hu
    have hI := (longSplit_integral_iff v hj _ _).mpr hu
    exact ⟨hI,hψ.trivial_integral _ hI⟩
  by_cases hz : t-x.val⁻¹ ∈ O ∧
      z ∈ inversionUnipotentIntegers v (removeSimple (Fin.rev j) (Fin.rev i))
  · rw [Set.indicator_of_mem (hm.mpr hz),ite_eq_left hz]
  · rw [Set.indicator_of_notMem (fun h => hz (hm.mp h)),ite_eq_right hz]

end LongestSplit

section LongestCutoff

open Matrix

open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.Exhaustion Whittaker.Genericity

local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "Nint" => inversionUnipotentIntegers v L
local notation "O" => Place.subring (Place.fin v)
local notation "π" => (v.uniformizer : Fv)

theorem upperUnipotentRoot_mem_integral_iff {i j : Fin n} (h : i < j) (x : Fv) :
    upperUnipotentRoot h x ∈ Nint ↔ ‖x‖ ≤ 1 := by
  change GeneralLinearGroup.transvection i j h.ne x ∈ integralSubgroup n O ↔ _
  refine ⟨?_,fun hx => transvection_mem_integralSubgroup O h.ne (Local.mem_integers.mpr hx)⟩
  intro hx
  rw [integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff] at hx
  have he := hx.1 i j
  change Matrix.transvection i j x i j ∈ O at he
  have hval : Matrix.transvection i j x i j = x := by simp [Matrix.transvection,h.ne]
  exact Local.mem_integers.mp (hval ▸ he)

private theorem contraction_simpleRoot {i j : Fin n} (h : IsSimpleRoot i j) (x : Fv) (m : ℕ) :
    contraction v m (upperUnipotentRoot h.lt x) = upperUnipotentRoot h.lt (π^m*x) := by
  let b : Fin n → ℤ := fun k => ((m*k.val : ℕ) : ℤ)
  let d := Gn.diag (diagonalPowers (n := n) v m)
  have he : torusDiagonal v b = d := by
    unfold torusDiagonal
    apply congrArg (Gn.diag : (Fin n → Fvˣ) → _)
    funext k
    change v.uniformizer ^ ((m*k.val : ℕ) : ℤ) = v.uniformizer ^ (m*k.val)
    rw [zpow_natCast]
  have hj : b j-b i = (m : ℤ) := by
    change i.val+1 = j.val at h
    simp only [b,← h,Nat.mul_add,mul_one,Nat.cast_add]
    ring
  apply Subtype.ext
  change (Gn.diag (diagonalPowers v m)⁻¹ * (upperUnipotentRoot h.lt x).val *
    (Gn.diag (diagonalPowers v m)⁻¹)⁻¹) = _
  rw [map_inv]
  change d⁻¹ * (upperUnipotentRoot h.lt x).val * d⁻¹⁻¹ = _
  rw [inv_inv,← he,torusDiagonal_conj_upperRoot v b h.lt x,hj,zpow_natCast]

theorem upperUnipotentRoot_mem_level_iff {i j : Fin n} (h : IsSimpleRoot i j)
    (t : Fv) (m : ℕ) :
    upperUnipotentRoot h.lt t ∈ unipotentLevel v m ↔ t ∈ rootCutoff v m := by
  change contraction v m (upperUnipotentRoot h.lt t) ∈ Nint ↔ ‖t‖ ≤ v.step^m
  rw [contraction_simpleRoot v h t m,upperUnipotentRoot_mem_integral_iff,norm_mul,norm_pow]
  rw [uniformizer_norm v,inv_pow,inv_mul_le_iff₀ (pow_pos v.step_pos _),mul_one]

theorem longSplit_level_iff_of_integral_base {i j : Fin n} (h : IsSimpleRoot i j)
    (t : Fv) (z : inversionUnipotent Fv (removeSimple i j))
    (hz : z ∈ inversionUnipotentIntegers v (removeSimple i j)) (m : ℕ) :
    longSplit v h (t,z) ∈ unipotentLevel v m ↔ t ∈ rootCutoff v m := by
  let u₀ := longSplit v h (0,z)
  let e := upperUnipotentRoot h.lt t
  have hU₀ : u₀ ∈ Nint :=
    (longSplit_integral_iff v h 0 z).mpr ⟨(Place.fin v).subring.zero_mem,hz⟩
  have hZ : u₀ ∈ unipotentLevel v 0 := by
    change contraction v 0 u₀ ∈ Nint
    simpa only [contraction_zero] using hU₀
  have hU : u₀ ∈ unipotentLevel v m := unipotentLevel_monotone v (Nat.zero_le m) hZ
  have hsplit : longSplit v h (t,z) = u₀ * e := longSplit_zero_mul_root v h t z
  rw [hsplit,← upperUnipotentRoot_mem_level_iff v h t m]
  let J := (unipotentLevel (n := n) v m).toSubgroup
  change u₀*e ∈ J ↔ e∈J
  have hU' : u₀ ∈ J := hU
  exact J.mul_mem_cancel_left hU'

end LongestCutoff

section Functional

open Matrix MeasureTheory MeasureTheory.Measure Topology Representation

open LinearAlgebra.GeneralLinear Arith Intertwining Intertwining.Smooth Whittaker.Genericity
open Whittaker.HaarIntegral Whittaker.Witness

variable (α : Fin n → ℂˣ) {i j : Fin n}
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "Nint" => inversionUnipotentIntegers v L
local notation "Vπ" => UnramifiedPrincipalSeriesSpace v α
local notation "s" => Equiv.swap i j
local notation "r" => ((α i : ℂ)/(α j : ℂ))

theorem whittakerFunctional_seed_eq_one (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv))
    (hψ : IsConductorZero v ψ) :
    whittakerFunctional v α ψ hψ.smoothGeneric (seedVector v α ψ hopen).val = 1 := by
  have hs : (seedNeighborhood v ψ : Set Nv) = Nint := by
    ext u
    refine ⟨fun m => m.1,fun m => ⟨m, hψ.trivial_integral u m⟩⟩
  rw [whittakerFunctional_openCell,seedVector_integral,hs,Measure.real_def,
    inversionUnipotentHaar_integers]
  simp

private theorem fullSimpleMap_sphericalVector (h : IsSimpleRoot i j) (hr : ‖r‖ < 1) :
    fullSimpleIntertwiningMap v α h hr (normalizedSphericalVector v α).val =
      gindikinKarpelevichFactor v r • (normalizedSphericalVector v (weylTwist s α)).val := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact (simpleIntertwiningKernel_integral_at v α h hr g).2

theorem simpleFunctional_comparison (h : IsSimpleRoot i j) (hr : ‖r‖<1)
    (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv)) (hψ : IsConductorZero v ψ) :
    gindikinKarpelevichFactor v r *
      sphericalWhittaker v (weylTwist s α) ψ hψ.smoothGeneric 1 =
    whittakerFunctional v (weylTwist s α) ψ hψ.smoothGeneric
      (fullSimpleIntertwiningMap v α h hr (seedVector v α ψ hopen).val) *
      sphericalWhittaker v α ψ hψ.smoothGeneric 1 := by
  let M := fullSimpleIntertwiningMap v α h hr
  let ℓ := whittakerFunctional v α ψ hψ.smoothGeneric
  let ℓ' := whittakerFunctional v (weylTwist s α) ψ hψ.smoothGeneric
  let ψM : Vπ →ₗ[ℂ] ℂ := ℓ'.comp M.toLinearMap
  have hCov (u : Nv) (f : Vπ) :
      ψM (unramifiedPrincipalSeries v α u.val f) = (ψ u : ℂ)*ψM f := by
    change ℓ' (M (unramifiedPrincipalSeries v α u.val f)) = (ψ u : ℂ)*ℓ' (M f)
    have hM : M (unramifiedPrincipalSeries v α u.val f) =
        unramifiedPrincipalSeries v (weylTwist s α) u.val (M f) := by
      exact congrArg (fun A : Vπ →ₗ[ℂ] UnramifiedPrincipalSeriesSpace v (weylTwist s α) => A f)
        (M.isIntertwining' u.val)
    rw [hM]
    exact whittakerFunctional_covariant v (weylTwist s α) ψ hψ.smoothGeneric u _
  obtain ⟨c,hc,_⟩ := whittakerFunctional_unique v α ψ hψ.smoothGeneric ψM hCov
  have c_eq : ℓ' (M (seedVector v α ψ hopen).val) = c := by
    let f : Vπ := (seedVector v α ψ hopen).val
    have hval := congrArg (fun A : Vπ →ₗ[ℂ] ℂ => A f) hc
    change ℓ' (M f) = c*ℓ f at hval
    rw [show ℓ f = 1 from whittakerFunctional_seed_eq_one v α ψ hopen hψ,mul_one] at hval
    exact hval
  have hW (b : Fin n → ℂˣ) : sphericalWhittaker v b ψ hψ.smoothGeneric 1 =
      whittakerFunctional v b ψ hψ.smoothGeneric (normalizedSphericalVector v b).val := by
    unfold sphericalWhittaker
    rw [map_one]
    rfl
  have hval := congrArg (fun A : Vπ →ₗ[ℂ] ℂ => A (normalizedSphericalVector v α).val) hc
  change ℓ' (M (normalizedSphericalVector v α).val) =
    c * ℓ (normalizedSphericalVector v α).val at hval
  have hM := fullSimpleMap_sphericalVector v α h hr
  change M (normalizedSphericalVector v α).val = _ at hM
  rw [hM, map_smul, smul_eq_mul] at hval
  rw [hW,hW]
  change _ = ℓ' (M (seedVector v α ψ hopen).val) * ℓ (normalizedSphericalVector v α).val
  rw [c_eq]
  exact hval

end Functional

section SeedIntegral

open Matrix MeasureTheory MeasureTheory.Measure Topology Filter
open scoped Classical

open LinearAlgebra.GeneralLinear Arith Intertwining Intertwining.Smooth Whittaker.Exhaustion
open Whittaker.Genericity Whittaker.Witness

variable (α : Fin n → ℂˣ) {i j : Fin n}
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "O" => Place.subring (Place.fin v)
local notation "w₀" => Gn.perm Fv L
local notation "μ" => unitAdditiveHaar v
local notation "q" => (v.asIdeal.absNorm : ℂ)
local notation "r" => ((α i : ℂ)/(α j : ℂ))

def simpleRootToLongest {a b : Fin n} (h : IsSimpleRoot a b) : Multiplicative Fv →* Nv :=
  (Subgroup.inclusion (show inversionUnipotent Fv (Equiv.swap a b * Spherical.removeSimple a b) ≤
      Nv by rw [Spherical.removeSimple_mul])).comp
    (inversionSimpleSection h _ (Spherical.removeSimple_ascent h))

def lowerRootCharacter (ψ : Nv →* ℂˣ) (h : IsSimpleRoot i j) : Multiplicative Fv →* ℂˣ :=
  ψ.comp (simpleRootToLongest v (rev_simple_root h))

theorem simpleSeed_cutoff_integral (h : IsSimpleRoot i j) (hr : ‖r‖<1)
    (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv)) (hψ : Spherical.IsConductorZero v ψ)
    (m : ℕ)
    (hc : Continuous (charVal v (lowerRootCharacter v ψ h))) :
    (∫ u in ((unipotentLevel v m : OpenSubgroup Nv) : Set Nv),
      (ψ u : ℂ) *
        (fullSimpleIntertwiningMap v α h hr (seedVector v α ψ hopen).val).val.val
          (w₀*u.val⁻¹) ∂inversionUnipotentHaar v L) =
      ∫ x, simpleRawWeight v r x *
        (rootCutoff v m : Set Fv).indicator (charVal v (lowerRootCharacter v ψ h)) x⁻¹ ∂μ := by
  let h' := rev_simple_root h
  let w := Spherical.removeSimple (Fin.rev j) (Fin.rev i)
  let Z := inversionUnipotent Fv w
  let OOld : Set Z := inversionUnipotentIntegers v w
  let ν := inversionUnipotentHaar v w
  let e := Spherical.longSplit v h'
  let χ := lowerRootCharacter v ψ h
  let R := simpleRawWeight v r
  let f := (seedVector v α ψ hopen).val
  let M := fullSimpleIntertwiningMap v α h hr f
  let J : Set Nv := ((unipotentLevel v m : OpenSubgroup Nv) : Set Nv)
  let B : Set Fv := rootCutoff v m
  have hJ : MeasurableSet J := (unipotentLevel (n := n) v m).isOpen.measurableSet
  have hO (x : Fv) (hx : ‖x‖≤1) : χ (Multiplicative.ofAdd x) = 1 :=
    hψ.trivial_integral _ ((upperUnipotentRoot_mem_integral_iff v h'.lt x).mpr hx)

  have hvalue (t : Fv) (z : Z) : M.val.val (w₀*(e (t,z)).val⁻¹) =
      if z ∈ OOld then ∫ x, R x * rootWindow v x⁻¹ t ∂μ else 0 := by
    change (∫ x, fullSimpleKernel v α h f (w₀*(e (t,z)).val⁻¹) x ∂μ) = _
    by_cases hz : z ∈ OOld
    · rw [ite_eq_left hz]
      apply integral_congr_ae
      filter_upwards [Measure.ae_ne μ (0 : Fv)] with x hx
      let a : Fvˣ := Units.mk0 x hx
      have hk := Spherical.simpleKernel_seed_longSplit v α h ψ hopen hψ t z a
      change fullSimpleKernel v α h f (w₀*(e (t,z)).val⁻¹) x =
        (q^v.ord a*r^(-v.ord a)) *
          (if t-x⁻¹∈O ∧ z∈OOld then 1 else 0) at hk
      rw [hk,show R x = q^v.ord a*r^(-v.ord a) from simpleRawWeight_unit v r a]
      have he : t-x⁻¹ ∈ O ↔ t-x⁻¹ ∈ (rootCutoff v 0 : Set Fv) := by
        change t-x⁻¹ ∈ O ↔ ‖t-x⁻¹‖≤v.step^0
        rw [pow_zero]
        exact Local.mem_integers
      by_cases hh : t-x⁻¹ ∈ O
      · rw [ite_eq_left ⟨hh,hz⟩,rootWindow,Set.indicator_of_mem (he.mp hh)]
      · rw [ite_eq_right (fun h => hh h.1),rootWindow,Set.indicator_of_notMem (fun h => hh (he.mpr h))]
    · rw [ite_eq_right hz,← integral_zero _ _]
      apply integral_congr_ae
      filter_upwards [Measure.ae_ne μ (0 : Fv)] with x hx
      let a : Fvˣ := Units.mk0 x hx
      have hk := Spherical.simpleKernel_seed_longSplit v α h ψ hopen hψ t z a
      change fullSimpleKernel v α h f (w₀*(e (t,z)).val⁻¹) x =
        (q^v.ord a*r^(-v.ord a)) *
          (if t-x⁻¹∈O ∧ z∈OOld then 1 else 0) at hk
      rw [hk,ite_eq_right (fun h => hz h.2),mul_zero]

  let H : Nv → ℂ := J.indicator (fun u => (ψ u : ℂ) * M.val.val (w₀*u.val⁻¹))
  let Ht : Fv → ℂ := B.indicator (fun t => charVal v χ t * ∫ x, R x * rootWindow v x⁻¹ t ∂μ)
  let Hz : Z → ℂ := OOld.indicator (fun _ => 1)

  have hProd (t : Fv) (z : Z) : H (e (t,z)) = Ht t * Hz z := by
    by_cases hz : z∈OOld
    · have hcut : e (t,z) ∈ J ↔ t∈B :=
        longSplit_level_iff_of_integral_base v h' t z hz m
      have hchar : (ψ (e (t,z)) : ℂ) = charVal v χ t := by
        have hmul : e (t,z) = e (0,z) * upperUnipotentRoot h'.lt t :=
          Spherical.longSplit_zero_mul_root v h' t z
        have hI : e (0,z) ∈ inversionUnipotentIntegers v L :=
          (Spherical.longSplit_integral_iff v h' 0 z).mpr ⟨(Place.fin v).subring.zero_mem,hz⟩
        rw [hmul,map_mul,hψ.trivial_integral _ hI,one_mul]
        rfl
      by_cases ht : t∈B
      · simp only [H,Ht,Hz,Set.indicator_of_mem (hcut.mpr ht),Set.indicator_of_mem ht,
          Set.indicator_of_mem hz,hvalue,ite_eq_left hz,hchar,mul_one]
      · have hn : e (t,z) ∉ J := fun h => ht (hcut.mp h)
        simp [H,Ht,Hz,hn,ht,hz]
    · by_cases ht : e (t,z) ∈ J
      · simp only [H,Hz,Set.indicator_of_mem ht,Set.indicator_of_notMem hz,hvalue,ite_eq_right hz,mul_zero]
      · simp [H,Hz,ht,hz]

  have hHz : (∫ z, Hz z ∂ν) = 1 := by
    have hzmeas : MeasurableSet OOld := (inversionUnipotentIntegers_isOpen v w).measurableSet
    change (∫ z, OOld.indicator (fun _ => (1 : ℂ)) z ∂ν) = _
    rw [integral_indicator_const (1 : ℂ) hzmeas]
    change ((inversionUnipotentHaar v w)
      (inversionUnipotentIntegers v w : Set Z)).toReal • (1 : ℂ) = 1
    have hmass : (inversionUnipotentHaar v w)
      (inversionUnipotentIntegers v w : Set Z) = 1 := inversionUnipotentHaar_integers v w
    exact congrArg (fun l : ENNReal => l.toReal • (1 : ℂ)) hmass |>.trans (by simp)
  have heμ : MeasurePreserving e (Measure.prod μ ν) (inversionUnipotentHaar v L) :=
    Spherical.longSplit_measurePreserving v h'
  change (∫ u in J, (ψ u : ℂ)*M.val.val (w₀*u.val⁻¹) ∂inversionUnipotentHaar v L) = _
  rw [← integral_indicator hJ]
  change (∫ u, H u ∂inversionUnipotentHaar v L) = _
  calc
    _ = ∫ p, H (e p) ∂Measure.prod μ ν :=
      (heμ.integral_comp e.toMeasurableEquiv.measurableEmbedding H).symm
    _ = ∫ p : Fv × Z, Ht p.1 * Hz p.2 ∂Measure.prod μ ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun p => hProd p.1 p.2)
    _ = ∫ t, Ht t ∂μ := by rw [integral_prod_mul,hHz,mul_one]
    _ = ∫ t in B, charVal v χ t * (∫ x, R x * rootWindow v x⁻¹ t ∂μ) ∂μ := by
      change (∫ t, B.indicator (fun t => charVal v χ t * (∫ x, R x * rootWindow v x⁻¹ t ∂μ)) t ∂μ) = _
      exact integral_indicator (rootCutoff_measurable v m)
    _ = _ := character_window_fubini v χ hc hO m R Inv.inv
      (simpleRawWeight_measurable v r) measurable_inv (simpleRawWeight_cutoff_integrable v α h hr m)

end SeedIntegral

section Exact

open Matrix Set Topology Filter MeasureTheory Representation
open scoped Classical

open LinearAlgebra.GeneralLinear Arith Intertwining Intertwining.Smooth Whittaker.Genericity
open Whittaker.Witness

variable (α : Fin n → ℂˣ) {i j : Fin n}
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "q" => (v.asIdeal.absNorm : ℂ)
local notation "r" => ((α i : ℂ)/(α j : ℂ))
local notation "s" => Equiv.swap i j

private theorem lowerChar_continuous (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv))
    (h : IsSimpleRoot i j) : Continuous (charVal v (lowerRootCharacter v ψ h)) := by
  have ch := Whittaker.HaarIntegral.continuous_character_of_open_ker v ψ hopen
  have hn : Continuous (fun t : Fv => upperUnipotentRoot (rev_simple_root h).lt t) := by
    apply continuous_induced_rng.mpr
    exact transvection_continuous (rev_simple_root h).lt.ne
  change Continuous (fun t : Fv => (ψ (upperUnipotentRoot (rev_simple_root h).lt t) : ℂ))
  exact Units.continuous_val.comp (ch.comp hn)

theorem simpleSeed_exact_partialIntegral (h : IsSimpleRoot i j) (hr : ‖r‖<1)
    (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv)) (hψ : Spherical.IsConductorZero v ψ)
    (m : ℕ) (hm : 1 ≤ m) :
    TruthMines.Core.NumberTheory.Automorphic.Whittaker.StableJacquet.partialIntegral v (weylTwist s α) ψ hopen m
      (fullSimpleIntertwiningMap v α h hr (seedVector v α ψ hopen).val) =
      (1-q⁻¹*r⁻¹)/(1-r) := by
  let χ := lowerRootCharacter v ψ h
  have hc : Continuous (charVal v χ) := lowerChar_continuous v ψ hopen h
  have hO (t : Fv) (ht : ‖t‖≤1) : χ (Multiplicative.ofAdd t) = 1 :=
    hψ.trivial_integral _ ((upperUnipotentRoot_mem_integral_iff v (rev_simple_root h).lt t).mpr ht)
  obtain ⟨a,ha,hχ⟩ := hψ.simple_witness _ _ (rev_simple_root h)
  have hw := simpleSeed_cutoff_integral v α h hr ψ hopen hψ m hc
  calc
    _ = _ := hw
    _ = _ := (integral_invCutoff_eq_radial v r χ m).trans
      ((integral_radial_cutoff v α h hr χ hc hO ha hχ m).trans (ite_eq_right (by omega)))

theorem simpleSeed_exact_whittakerFunctional (h : IsSimpleRoot i j) (hr : ‖r‖<1)
    (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv)) (hψ : Spherical.IsConductorZero v ψ) :
    whittakerFunctional v (weylTwist s α) ψ hψ.smoothGeneric
      (fullSimpleIntertwiningMap v α h hr (seedVector v α ψ hopen).val) =
      (1-q⁻¹*r⁻¹)/(1-r) := by
  let f := fullSimpleIntertwiningMap v α h hr (seedVector v α ψ hopen).val
  have hstable := TruthMines.Core.NumberTheory.Automorphic.Whittaker.StableJacquet.whittakerFunctional_eventually_partialIntegral
    v (weylTwist s α) ψ hopen hψ.smoothGeneric f
  obtain ⟨m,hm,hmge⟩ := (hstable.and (eventually_ge_atTop 1)).exists
  exact hm.symm.trans (simpleSeed_exact_partialIntegral v α h hr ψ hopen hψ m hmge)

/-- The adjacent Weyl relation in the convergence chamber. -/
theorem simpleWeyl_exact_functional_relation (h : IsSimpleRoot i j) (hr : ‖r‖<1)
    (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv)) (hψ : Spherical.IsConductorZero v ψ) :
    (1-q⁻¹*r) * Spherical.sphericalWhittaker v (weylTwist s α) ψ hψ.smoothGeneric 1 =
      (1-q⁻¹*r⁻¹) * Spherical.sphericalWhittaker v α ψ hψ.smoothGeneric 1 := by
  have he := Spherical.simpleFunctional_comparison v α h hr ψ hopen hψ
  rw [simpleSeed_exact_whittakerFunctional v α h hr ψ hopen hψ] at he
  let A := Spherical.sphericalWhittaker v (weylTwist s α) ψ hψ.smoothGeneric 1
  let B := Spherical.sphericalWhittaker v α ψ hψ.smoothGeneric 1
  have hne : r ≠ 1 := fun hh => by rw [hh,norm_one] at hr; exact (lt_irrefl _ hr).elim
  have hden : 1-r ≠ 0 := sub_ne_zero.mpr hne.symm
  let C := gindikinKarpelevichFactor v r
  let D := (1-q⁻¹*r⁻¹)/(1-r)
  change C * A = D * B at he
  have hC : C*(1-r)=1-q⁻¹*r := div_mul_cancel₀ _ hden
  have hD : D*(1-r)=1-q⁻¹*r⁻¹ := div_mul_cancel₀ _ hden
  change (1-q⁻¹*r)*A = (1-q⁻¹*r⁻¹)*B
  calc
    _ = (C*A)*(1-r) := by rw [← hC]; ring
    _ = (D*B)*(1-r) := by rw [he]
    _ = _ := by rw [← hD]; ring

end Exact

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
