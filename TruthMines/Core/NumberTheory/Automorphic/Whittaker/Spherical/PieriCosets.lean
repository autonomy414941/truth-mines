module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Theorem
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.Support

/-!
# The true minuscule double-coset action on spherical Whittaker values

The existing Schubert representatives give the Pieri multiplicities,
with the integral unipotent factor removed by conductor-zero covariance.
-/

@[expose] public section

open Matrix Set Topology Filter Representation
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Minuscule
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Exhaustion
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Genericity

open scoped BigOperators
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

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

private theorem minusculeDiagonal_eq_torus (I : Finset (Fin n)) :
    minusculeDiagonal v I = torusDiagonal v (stepTuple I) := by
  apply congrArg (Gn.diag : (Fin n → Fvˣ) → Gv)
  funext i
  by_cases hi : i ∈ I <;> simp [stepTuple,hi]

theorem torusDiagonal_mul (m l : Fin n → ℤ) :
    torusDiagonal v (m + l) = torusDiagonal v m * torusDiagonal v l := by
  rw [torusDiagonal,torusDiagonal,torusDiagonal,← map_mul]
  congr 1
  funext i
  simp [Pi.add_apply, _root_.zpow_add]

private theorem integrality_of_unit_power_nonneg {δ : ℤ} (hδ : 0 ≤ δ) : π^δ ∈ O := by
  have hπ : π ∈ O := Local.mem_integers.mpr (by
    have hn : ‖π‖ = v.step⁻¹ := by
      simpa only [v.ord_uniformizer,_root_.zpow_neg_one] using v.norm_eq v.uniformizer
    rw [hn]
    exact inv_le_one_of_one_le₀ v.one_lt_step.le)
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hδ
  rw [zpow_natCast]
  exact (Place.fin v).subring.pow_mem hπ _

private theorem conj_dominant_entries (m : Fin n → ℤ) (hm : Antitone m) (u : Nv)
    (hu : ∀ i j : Fin n, u.val.val i j ∈ O) :
    ∀ i j : Fin n, (diagConjUpper v (torusUnits v m) u).val.val i j ∈ O := by
  intro i j
  change (Gn.diag (torusUnits v m)*u.val*(Gn.diag (torusUnits v m))⁻¹).val i j ∈ O
  rw [Gn.diag_conj]
  by_cases hij : i < j
  · have he : ((torusUnits v m i / torusUnits v m j : Fvˣ) : Fv) = π^(m i-m j) := by
      simp [torusUnits,div_eq_mul_inv,← _root_.zpow_sub,Units.val_zpow_eq_zpow_val]
    rw [he]
    exact (Place.fin v).subring.mul_mem (integrality_of_unit_power_nonneg v (sub_nonneg.mpr (hm hij.le))) (hu i j)
  · have hN := (congrArg (fun H : Subgroup Gv => u.val ∈ H)
        (longestInversion_eq_upperUnipotent (F := Fv) (n := n))).mp u.property
    rw [(Gn.mem_N u.val).mp hN (le_of_not_gt hij)]
    by_cases he : i = j
    · subst j
      simp
    · simp [Matrix.one_apply_ne he]

theorem conj_dominant_integral (m : Fin n → ℤ) (hm : Antitone m)
    (u : Nv) (hu : u ∈ Nint) : diagConjUpper v (torusUnits v m) u ∈ Nint := by
  have int_iff (g : Nv) : g ∈ Nint ↔
      (∀ i j : Fin n, g.val.val i j ∈ O) ∧ ∀ i j : Fin n, (g⁻¹).val.val i j ∈ O := by
    change g.val ∈ integralSubgroup n O ↔ _
    rw [integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff]
    rfl
  obtain ⟨h,h'⟩ := (int_iff u).mp hu
  apply (int_iff _).mpr
  refine ⟨conj_dominant_entries v m hm u h,?_⟩
  rw [← map_inv]
  exact conj_dominant_entries v m hm u⁻¹ h'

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
      (torusDiagonal v m * (schubertRepresentative v I c).val) =
    sphericalWhittaker v α ψ hψ.smoothGeneric (torusDiagonal v (m+stepTuple I)) := by
  let u := liftedUnipotentLongest v I c
  let u' := diagConjUpper v (torusUnits v m) u
  let d := torusDiagonal v m
  have hu : u ∈ Nint := (liftedUnipotent v I c).property
  have hu' := hψ.trivial_integral u' (conj_dominant_integral v m hm u hu)
  have he : d * (schubertRepresentative v I c).val =
      u'.val * torusDiagonal v (m+stepTuple I) := by
    rw [schubertRepresentative_val, torusDiagonal_mul, ← minusculeDiagonal_eq_torus]
    change d * (u.val * minusculeDiagonal v I) =
      (d*u.val*d⁻¹)*(d*minusculeDiagonal v I)
    group
  change sphericalWhittaker v α ψ hψ.smoothGeneric (d * (schubertRepresentative v I c).val) = _
  rw [he,sphericalWhittaker_left,hu',Units.val_one,one_mul]

set_option maxHeartbeats 650000 in
private theorem sphericalWhittaker_sameCoset (ψ : Nv →* ℂˣ) (hψ : SmoothGeneric ψ)
    (g : Gv) {x y : Gv}
    (h : QuotientGroup.mk (s := Kv) x = QuotientGroup.mk y) :
    sphericalWhittaker v α ψ hψ (g*x) = sphericalWhittaker v α ψ hψ (g*y) := by
  let πG := unramifiedPrincipalSeries v α
  let w := normalizedSphericalVector v α
  have he := sphericalAction_eq_of_coset_eq (V := UnramifiedPrincipalSeriesSpace v α)
    v (unramifiedPrincipalSeries v α) (normalizedSphericalVector v α) h
  have hv := congrArg ((whittakerFunctional v α ψ hψ).comp (πG g)) he
  unfold sphericalWhittaker
  rw [map_mul,map_mul]
  exact hv

theorem minusculeWhittaker_raw (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (m : Fin n → ℤ) (hm : Antitone m) (I : Finset (Fin n)) :
    ((residueCardSqrt v : ℂ)^(I.card*(n-I.card)) * minusculeEulerCoefficient α I.card) *
       sphericalWhittaker v α ψ hψ.smoothGeneric (torusDiagonal v m) =
    ∑ J : {J : Finset (Fin n) // J.card = I.card},
      (v.asIdeal.absNorm : ℂ)^(minusculeFreePositions J.val).card *
        sphericalWhittaker v α ψ hψ.smoothGeneric (torusDiagonal v (m+stepTuple J.val)) := by
  classical
  let a := minusculeDiagonal v I
  let d := torusDiagonal v m
  let πG := unramifiedPrincipalSeries v α
  let w := normalizedSphericalVector v α
  let W := sphericalWhittaker v α ψ hψ.smoothGeneric
  let S := sphericalCosetSupport v a
  let hS := sphericalCosetSupport_finite v a
  let : Fintype S := hS.fintype
  let : Fintype (Local.res Fv) := Fintype.ofFinite _
  let JType := {J : Finset (Fin n) // J.card = I.card}
  let CellData := Σ J : JType, minusculeFreePositions J.val → Local.res Fv
  let e : CellData ≃ S := minusculeSchubertClassEquiv v I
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
  have hq : Fintype.card (Local.res Fv) = v.asIdeal.absNorm := by
    exact Nat.card_eq_fintype_card.symm.trans v.card_res
  change t * W d = _
  calc
    _ = ∑ c ∈ hS.toFinset, W (d*Quotient.out c) := hHecke.symm
    _ = ∑ c : S, W (d*Quotient.out c.val) :=
      Finset.sum_subtype _ (by intro c; simp [S]) _
    _ = ∑ y : CellData, W (d*(schubertRepresentative v y.1.val y.2).val) := by
      rw [← e.sum_comp (fun c : S => W (d*Quotient.out c.val))]
      apply Finset.sum_congr rfl
      intro y _
      apply sphericalWhittaker_sameCoset
      exact Quotient.out_eq _
    _ = ∑ J : JType, ∑ c : minusculeFreePositions J.val → Local.res Fv,
        W (d*(schubertRepresentative v J.val c).val)   :=
      Fintype.sum_sigma' (ι := JType)
        (α := fun J => minusculeFreePositions J.val → Local.res Fv)
        (fun J c => W (d*(schubertRepresentative v J.val c).val))
    _ = _ := by
      simp only [W,d,whittaker_schubert_cell v α ψ hψ m hm,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,Fintype.card_fun,Fintype.card_coe,hq,Nat.cast_pow]
      rfl

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
