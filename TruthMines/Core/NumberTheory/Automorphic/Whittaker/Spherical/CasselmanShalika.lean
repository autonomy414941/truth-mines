module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LaurentIntegral
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.Factorization
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CentralShift
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.Functional

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.JointRationality

/-! # Casselman Shalika -/

@[expose] public section

open Matrix Set Topology

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open RankinSelberg

open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.Genericity
open Whittaker.Spherical.CasselmanAlgebra

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Nv" => inversionUnipotent Fv (Fin.revPerm (n := n))
local notation "q" => (v.asIdeal.absNorm : ℂ)

/-- The Euler product dictated by the open-cell Haar normalization.
It is the existing normalized Weyl denominator for the longest element. -/
def casselmanShalikaEuler (α : Fin n → ℂˣ) : ℂ :=
  Intertwining.Smooth.normalizedWeylDenominator v (Fin.revPerm (n := n)) α

theorem casselmanShalikaEuler_eq_denominator (α : Fin n → ℂˣ) :
    casselmanShalikaEuler v α = denominator q⁻¹ (fun i => (α i : ℂ)) := by
  classical
  let e : Intertwining.WeylInversion (Fin.revPerm (n := n)) ≃
      {p : Fin n × Fin n // p ∈ positiveRootPairs n} :=
    { toFun p := ⟨(Fin.rev p.val.2, Fin.rev p.val.1), mem_positiveRootPairs.mpr (by
        have h : p.val.1 < p.val.2 := p.property.1
        change Fin.rev p.val.2 < Fin.rev p.val.1
        simpa using h)⟩
      invFun p := ⟨(Fin.rev p.val.2, Fin.rev p.val.1), by
        have h := mem_positiveRootPairs.mp p.property
        change Fin.rev p.val.2 < Fin.rev p.val.1 ∧
          Fin.rev (Fin.rev p.val.1) < Fin.rev (Fin.rev p.val.2)
        simpa using h⟩
      left_inv p := by apply Subtype.ext; ext <;> simp
      right_inv p := by apply Subtype.ext; ext <;> simp }
  rw [casselmanShalikaEuler, Intertwining.Smooth.normalizedWeylDenominator, denominator]
  rw [Finset.prod_subtype (positiveRootPairs n) (fun _ => Iff.rfl)]
  apply Fintype.prod_equiv e _ _
  intro p
  have he : (e p).val = (Fin.rev p.val.2, Fin.rev p.val.1) := rfl
  rw [rootFactor, Intertwining.inversionRootRatio, Fin.revPerm_symm, he]
  all_goals rfl

theorem sphericalWhittaker_at_one (α : Fin n → ℂˣ) (ψ : Nv →* ℂˣ)
    (hψ : IsConductorZero v ψ) :
    sphericalWhittaker v α ψ hψ.smoothGeneric 1 = casselmanShalikaEuler v α := by
  obtain ⟨S,b,hS,hzero,hb,hF⟩ := exists_sphericalWhittaker_laurent v ψ hψ
  have hq : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq₀ : q ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans
      (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have hq₁ : ‖q⁻¹‖ < 1 := by
    rw [norm_inv,Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ hq
  have hW (a : Fin n → ℂ) (i j : Fin n) (hij : i.val+1 = j.val)
      (ha : ∀ k, a k ≠ 0) (hr : ‖a i/a j‖ < 1) :
      rootFactor q⁻¹ a (i,j) * laurentValue S b (a ∘ Equiv.swap i j) =
        rootFactor q⁻¹ a (j,i) * laurentValue S b a := by
    let a' (k : Fin n) : ℂˣ := Units.mk0 (a k) (ha k)
    have he := simpleWeyl_exact_functional_relation v a' hij hr ψ hψ.smoothGeneric.1 hψ
    simp only [hF] at he
    have hw : (fun k => (weylTwist (Equiv.swap i j) a' k : ℂ)) = a ∘ Equiv.swap i j := by
      funext k
      simp [weylTwist,a']
    rw [hw] at he
    simpa only [rootFactor,a',Units.val_mk0,inv_div] using he
  rw [hF, casselmanShalikaEuler_eq_denominator]
  exact laurentValue_eq_denominator q⁻¹ (inv_ne_zero hq₀) hq₁ S b hS hzero hb hW
    (fun i => (α i : ℂ)) (fun i => (α i).ne_zero)

section PositiveRank

variable [NeZero n]

def centralShift (m : Fin n → ℤ) : ℤ :=
  m ⟨n-1,Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩

private theorem centralShift_le (m : Fin n → ℤ) (hm : Antitone m) (i : Fin n) :
    centralShift m ≤ m i := by
  apply hm
  change i.val ≤ n-1
  have hi := i.isLt
  omega

def shiftedPartition (m : Fin n → ℤ) (hm : Antitone m) : SchurPartition n :=
  ⟨fun i => (m i - centralShift m).toNat,
    fun _i _j hij => Int.toNat_le_toNat (sub_le_sub_right (hm hij) _)⟩

theorem castShape_shiftedPartition_add (m : Fin n → ℤ) (hm : Antitone m) :
    castShape (shiftedPartition m hm).val + (fun _ => centralShift m) = m := by
  funext i
  change ((m i-centralShift m).toNat : ℤ) + centralShift m = m i
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr (centralShift_le m hm i))]
  ring

/-- The Laurent Schur character of an integral dominant highest weight. -/
def integralSchur (α : Fin n → ℂˣ) (m : Fin n → ℤ) (hm : Antitone m) : ℂ :=
  centralMonomial α (centralShift m) *
    MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial (shiftedPartition m hm))

omit [NeZero n] in
private theorem normalizedTorusValue_zero (α : Fin n → ℂˣ) (ψ : Nv →* ℂˣ)
    (hψ : SmoothGeneric ψ) :
    normalizedTorusValue v α ψ hψ 0 = sphericalWhittaker v α ψ hψ 1 := by
  have hT : iwasawaDiagonal v (0 : Fin n → ℤ) = 1 := by
    unfold iwasawaDiagonal
    have h : (fun i : Fin n => v.uniformizer ^ (0 : Fin n → ℤ) i) = 1 := by
      funext i
      change v.uniformizer ^ (0 : ℤ) = 1
      exact zpow_zero _
    rw [h,map_one]
  have hδ : torusHalf v (0 : Fin n → ℤ) = 1 := by
    unfold torusHalf
    simp [borelHalfModulus,torusUnits]
  rw [normalizedTorusValue,hT,hδ,div_one]

/-- The full Haar-normalized formula, including repeated parameters and off-chamber vanishing. -/
theorem casselmanShalika (α : Fin n → ℂˣ) (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (m : Fin n → ℤ) :
    sphericalWhittaker v α ψ hψ.smoothGeneric (iwasawaDiagonal v m) =
      if hm : Antitone m then
        torusHalf v m * casselmanShalikaEuler v α * integralSchur α m hm
      else 0 := by
  classical
  have hW := torus_value_eq v α ψ hψ.smoothGeneric m
  by_cases hm : Antitone m
  · rw [dite_eq_left hm,hW]
    have hshift := normalizedTorusValue_uniform_shift v α ψ hψ.smoothGeneric
      (castShape (shiftedPartition m hm).val) (centralShift m)
    rw [castShape_shiftedPartition_add m hm,
      normalizedTorusValue_schur_shape α v ψ hψ (shiftedPartition m hm),
      normalizedTorusValue_zero v α ψ hψ.smoothGeneric,
      sphericalWhittaker_at_one v α ψ hψ] at hshift
    rw [hshift]
    unfold integralSchur
    rw [schurPolynomial_eq_triangular]
    ring
  · rw [dite_eq_right hm,hW, normalizedTorusValue_non_dominant v α ψ hψ m hm,mul_zero]

end PositiveRank
end Spherical
