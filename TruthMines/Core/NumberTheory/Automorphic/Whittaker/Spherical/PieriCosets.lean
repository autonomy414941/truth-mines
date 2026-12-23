module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Theorem
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.Support
import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas

/-! # Pieri Cosets -/

@[expose] public section

open Matrix Set Topology Filter Representation

open scoped BigOperators
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open RankinSelberg

open LinearAlgebra.GeneralLinear Arith Minuscule Intertwining Whittaker.Exhaustion
open Whittaker.Genericity

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
variable (α : Fin n → ℂˣ)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "π" => (v.uniformizer : Fv)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Nv" => inversionUnipotent Fv (Fin.revPerm (n := n))
local notation "O" => Place.subring (Place.fin v)
local notation "Nint" => inversionUnipotentIntegers v (Fin.revPerm (n := n))

def stepTuple (I : Finset (Fin n)) (i : Fin n) : ℤ := if i ∈ I then 1 else 0

def torusUnits (m : Fin n → ℤ) (i : Fin n) : Fvˣ := v.uniformizer ^ m i

theorem borel_diag_orders (m : Fin n → ℤ) :
    (fun i => v.ord (upperBorelDiagonal n (diagonalInBorel (torusUnits v m)) i)) = m := by
  funext i
  simp [torusUnits,v.ord_zpow,v.ord_uniformizer]

private theorem minusculeDiagonal_eq_torus (I : Finset (Fin n)) :
    minusculeDiagonal v I = iwasawaDiagonal v (stepTuple I) := by
  apply congrArg (Gn.diag : (Fin n → Fvˣ) → Gv)
  funext i
  by_cases hi : i ∈ I <;> simp [stepTuple,hi]

theorem torusDiagonal_mul (m l : Fin n → ℤ) :
    iwasawaDiagonal v (m + l) = iwasawaDiagonal v m * iwasawaDiagonal v l := by
  rw [iwasawaDiagonal,iwasawaDiagonal,iwasawaDiagonal,← map_mul]
  congr 1
  funext i
  simp [Pi.add_apply, _root_.zpow_add]

theorem conj_dominant_integral (m : Fin n → ℤ) (hm : Antitone m)
    (u : Nv) (hu : u ∈ Nint) : diagConjUpper v (torusUnits v m) u ∈ Nint := by
  apply diagConjUpper_preserves_integral v _ _ u hu
  intro i j hij
  have he : ((torusUnits v m i / torusUnits v m j : Fvˣ) : Fv) = π^(m i-m j) := by
    simp [torusUnits, div_eq_mul_inv, ← _root_.zpow_sub, Units.val_zpow_eq_zpow_val]
  rw [he]
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (hm hij.le))
  rw [hk, zpow_natCast]
  exact uniformizer_natPow_integral v k

private def liftedUnipotentLongest (I : Finset (Fin n)) (c : minusculeFreePositions I → Local.res Fv) : Nv :=
  ⟨(liftedUnipotent v I c).val, by
    rw [longestInversion_eq_upperUnipotent,Gn.mem_N]
    intro i j h
    rcases h.lt_or_eq with h|h
    · rw [Matrix.one_apply_ne h.ne']
      exact (liftedUnipotentBorel v I c).property.1 h
    · subst j
      rw [Matrix.one_apply_eq]
      exact congrArg Units.val (congrFun (liftedUnipotentBorel_diagonal v I c) i)⟩

theorem whittaker_schubert_cell (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (m : Fin n → ℤ) (hm : Antitone m) (I : Finset (Fin n))
    (c : minusculeFreePositions I → Local.res Fv) :
    sphericalWhittaker v α ψ hψ.smoothGeneric
      (iwasawaDiagonal v m * (schubertRepresentative v I c).val) =
    sphericalWhittaker v α ψ hψ.smoothGeneric (iwasawaDiagonal v (m+stepTuple I)) := by
  let u := liftedUnipotentLongest v I c
  let u' := diagConjUpper v (torusUnits v m) u
  let d := iwasawaDiagonal v m
  have hu : u ∈ Nint := (liftedUnipotent v I c).property
  have hu' := hψ.trivial_integral u' (conj_dominant_integral v m hm u hu)
  have he : d * (schubertRepresentative v I c).val =
      u'.val * iwasawaDiagonal v (m+stepTuple I) := by
    rw [schubertRepresentative_val, torusDiagonal_mul, ← minusculeDiagonal_eq_torus]
    change d * (u.val * minusculeDiagonal v I) =
      (d*u.val*d⁻¹)*(d*minusculeDiagonal v I)
    group
  change sphericalWhittaker v α ψ hψ.smoothGeneric (d * (schubertRepresentative v I c).val) = _
  rw [he,sphericalWhittaker_left,hu',Units.val_one,one_mul]

set_option maxHeartbeats 400000 in
theorem minusculeWhittaker_raw (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (m : Fin n → ℤ) (hm : Antitone m) (I : Finset (Fin n)) :
    ((residueCardSqrt v : ℂ)^(I.card*(n-I.card)) * minusculeEulerCoefficient α I.card) *
       sphericalWhittaker v α ψ hψ.smoothGeneric (iwasawaDiagonal v m) =
    ∑ J : {J : Finset (Fin n) // J.card = I.card},
      (v.asIdeal.absNorm : ℂ)^(minusculeFreePositions J.val).card *
        sphericalWhittaker v α ψ hψ.smoothGeneric (iwasawaDiagonal v (m+stepTuple J.val)) := by
  classical
  let a := minusculeDiagonal v I
  let d := iwasawaDiagonal v m
  let πG := unramifiedPrincipalSeries v α
  let w := normalizedSphericalVector v α
  let W := sphericalWhittaker v α ψ hψ.smoothGeneric
  let hS := sphericalCosetSupport_finite v a
  let : Fintype (Local.res Fv) := Fintype.ofFinite _
  let JType := {J : Finset (Fin n) // J.card = I.card}
  let l : UnramifiedPrincipalSeriesSpace v α →ₗ[ℂ] ℂ :=
    (whittakerFunctional v α ψ hψ.smoothGeneric).comp (πG d)
  let t : ℂ := (residueCardSqrt v : ℂ)^(I.card*(n-I.card))*minusculeEulerCoefficient α I.card
  have hHecke := congrArg (fun w : UnramifiedSphericalSpace v α => l w.val)
    (sphericalHeckeOperator_minuscule_apply v α I w)
  change l (∑ c ∈ hS.toFinset, πG (Quotient.out c) w.val) = l (t • w.val) at hHecke
  rw [map_sum,map_smul] at hHecke
  have hL (x : Gv) : l (πG x w.val) = W (d*x) := by
    change _ = whittakerFunctional v α ψ hψ.smoothGeneric (πG (d*x) w.val)
    rw [map_mul]
    rfl
  simp only [hL,smul_eq_mul] at hHecke
  have hc (x y : Gv) (eq : QuotientGroup.mk (s := Kv) x = QuotientGroup.mk y) :
      W (d*x) = W (d*y) := by
    have ha : πG x w.val = πG y w.val :=
      sphericalAction_eq_of_coset_eq (n := n) (V := UnramifiedPrincipalSeriesSpace v α)
        v πG w (x := x) (y := y) eq
    exact (hL x).symm.trans ((congrArg (fun z : UnramifiedPrincipalSeriesSpace v α => l z) ha).trans (hL y))
  have hq : Fintype.card (Local.res Fv) = v.asIdeal.absNorm := by
    exact Nat.card_eq_fintype_card.symm.trans v.card_res
  change t * W d = _
  calc
    _ = ∑ c ∈ hS.toFinset, W (d*Quotient.out c) := hHecke.symm
    _ = ∑ J : JType, ∑ c : minusculeFreePositions J.val → Local.res Fv,
        W (d * (schubertRepresentative v J.val c).val) :=
      minusculeCosetSum_eq_schubert (M := ℂ) v I (fun x => W (d*x)) hc
    _ = _ := by
      simp only [W,d,whittaker_schubert_cell v α ψ hψ m hm,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,Fintype.card_fun,Fintype.card_coe,hq,Nat.cast_pow]
      rfl

end Spherical
