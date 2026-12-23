module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UniformStability
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.IwasawaExponents
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.Support

/-!
# The actual spherical Jacquet integral as a positive-root Laurent polynomial
-/

@[expose] public section

open Filter Matrix Set Topology MeasureTheory
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.StableJacquet TruthMines.Core.NumberTheory.Automorphic.Whittaker.UniformJacquet

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.Exhaustion Whittaker.Genericity
open Whittaker.Support Whittaker.Spherical.CasselmanAlgebra

private theorem integral_eq_sum_over_finite_fibers
    {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (J : Set Ω) (hJ : MeasurableSet J)
    (E : Ω → T) (S : Finset T) (hS : ∀ u ∈ J, E u ∈ S)
    (hE : ∀ e, MeasurableSet (E ⁻¹' {e})) (W : Ω → ℂ) (hW : IntegrableOn W J μ)
    (χ : T → ℂ) :
    (∫ u in J, W u * χ (E u) ∂μ) =
      ∑ e ∈ S, (∫ u in J ∩ E ⁻¹' {e}, W u ∂μ) * χ e := by
  classical
  let C (e : T) := J ∩ E ⁻¹' {e}
  have hm (e : T) : MeasurableSet (C e) := hJ.inter (hE e)
  have heq (u : Ω) : J.indicator (fun u => W u * χ (E u)) u =
      ∑ e ∈ S, (C e).indicator W u * χ e := by
    by_cases hu : u ∈ J
    · rw [Set.indicator_of_mem hu,Finset.sum_eq_single_of_mem (E u) (hS u hu)]
      · rw [Set.indicator_of_mem (show u ∈ C (E u) from ⟨hu,rfl⟩)]
      · intro e he hne
        have hnot : u ∉ C e := fun h => hne h.2.symm
        rw [Set.indicator_of_notMem hnot,zero_mul]
    · rw [Set.indicator_of_notMem hu]
      symm
      apply Finset.sum_eq_zero
      intro e _
      rw [Set.indicator_of_notMem (fun h : u ∈ C e => hu h.1),zero_mul]
  rw [← integral_indicator hJ]
  simp only [heq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro e _
    rw [integral_mul_const,integral_indicator (hm e)]
  · intro e he
    apply Integrable.mul_const
    rw [integrable_indicator_iff (hm e)]
    exact hW.mono_set Set.inter_subset_left

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "w₀" => Gn.perm Fv L
local notation "μ" => inversionUnipotentHaar v L

private theorem spherical_family_common_level :
    UniformRightFixed (n := n) v (fun α => α)
      (fun α => (normalizedSphericalVector v α).val) := by
  refine ⟨⟨Kv,finitePlaceIntegralSubgroup_isOpen n v⟩,fun α g hg => ?_⟩
  exact (normalizedSphericalVector v α).property ⟨g,hg⟩

/-- A finite positive-root-cone Laurent expression for the actual Haar
spherical Whittaker specialization. Its coefficient at zero is exactly one. -/
theorem exists_sphericalWhittaker_laurent (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ) :
    ∃ S : Finset (Exponent n), ∃ b : Exponent n → ℂ,
      (∀ e ∈ S, PositiveCone e) ∧ (0 : Exponent n) ∈ S ∧ b 0 = 1 ∧
      ∀ α : Fin n → ℂˣ, sphericalWhittaker v α ψ hψ.smoothGeneric 1 =
        laurentValue S b (fun i => (α i : ℂ)) := by
  classical
  obtain ⟨M,hM⟩ := uniform_stabilization v (fun α => α) ψ hψ.smoothGeneric
    (fun α => (normalizedSphericalVector v α).val) (spherical_family_common_level v)
  let J : Set Nv := ((unipotentLevel v M : OpenSubgroup Nv) : Set Nv)
  let E (u : Nv) := iwasawaOrders v (w₀ * u.val⁻¹)
  let W (u : Nv) := integrand v (fun _ : Fin n => 1) ψ (normalizedSphericalVector v (fun _ : Fin n => 1)).val u
  have hE : IsLocallyConstant E := (iwasawaOrders_isLocallyConstant v).comp_continuous
    (continuous_const.mul (continuous_inv.comp continuous_subtype_val))
  have hJc : IsCompact J := unipotentLevel_isCompact v M
  have hJo : IsOpen J := (unipotentLevel v M).isOpen
  have hf : (E '' J).Finite := isCompact_iff_finite.mp (hJc.image hE.continuous)
  let S := hf.toFinset
  let b (e : Exponent n) := ∫ u in J ∩ E ⁻¹' {e}, W u ∂μ
  let IntU := inversionUnipotentIntegers v L
  have hzero (u : Nv) : E u = 0 ↔ u ∈ IntU := by
    change iwasawaOrders v (w₀ * (u⁻¹).val) = 0 ↔ _
    rw [iwasawaOrders_eq_zero_iff v u⁻¹]
    exact IntU.inv_mem_iff
  have hIntU : (IntU : Set Nv) ⊆ J := by
    intro u hu
    apply unipotentLevel_monotone v (Nat.zero_le M)
    change contraction v 0 u ∈ IntU
    have hd : diagonalPowers (n := n) v 0 = 1 := by
      funext i
      simp [diagonalPowers]
    have hs : contraction v 0 u = u := by
      apply Subtype.ext
      change Gn.diag (diagonalPowers (n := n) v 0)⁻¹ * u.val *
        (Gn.diag (diagonalPowers (n := n) v 0)⁻¹)⁻¹ = u.val
      rw [hd,inv_one,map_one,inv_one,one_mul,mul_one]
    rwa [hs]
  have h0j : J ∩ E ⁻¹' {(0 : Exponent n)} = (IntU : Set Nv) := by
    ext u
    exact ⟨fun h => (hzero u).mp h.2,fun h => ⟨hIntU h,(hzero u).mpr h⟩⟩
  have h0S : (0 : Exponent n) ∈ S := hf.mem_toFinset.mpr
    ⟨1,hIntU IntU.one_mem,(hzero 1).mpr IntU.one_mem⟩
  have h0b : b 0 = 1 := by
    change (∫ u in J ∩ E ⁻¹' {0}, W u ∂μ) = _
    rw [h0j]
    have hmeas : MeasurableSet (IntU : Set Nv) := (inversionUnipotentIntegers_isOpen v L).measurableSet
    have hW1 (u : Nv) (hu : u ∈ IntU) : W u = 1 := by
      change (ψ u : ℂ)*value v (fun _ : Fin n => 1) (w₀*u.val⁻¹)
        (normalizedSphericalVector v (fun _ : Fin n => 1)).val = 1
      rw [hψ.trivial_integral u hu,Units.val_one,one_mul]
      exact sphericalValue_trivial_eq_one_of_zero_orders v _ ((hzero u).mpr hu)
    calc
      _ = ∫ _ in (IntU : Set Nv), (1:ℂ) ∂μ := setIntegral_congr_fun hmeas hW1
      _ = 1 := by
        rw [setIntegral_const,measureReal_def]
        have hm : μ (IntU : Set Nv) = 1 := inversionUnipotentHaar_integers v L
        exact congrArg (fun l : ENNReal => l.toReal • (1 : ℂ)) hm |>.trans (by simp)
  refine ⟨S,b,?_,h0S,h0b,?_⟩
  · intro e he
    obtain ⟨u,hu,heu⟩ := hf.mem_toFinset.mp he
    rw [← heu]
    exact iwasawaOrders_positiveCone v u⁻¹
  · intro α
    have hW (u : Nv) : integrand v α ψ (normalizedSphericalVector v α).val u =
        W u * monomialValue (E u) (fun i => (α i : ℂ)) := by
      change (ψ u : ℂ) * value v α (w₀*u.val⁻¹) (normalizedSphericalVector v α).val = _
      rw [sphericalValue_laurent_factor v α (w₀*u.val⁻¹),← mul_assoc]
      rfl
    have hWI : IntegrableOn W J μ := integrand_integrableOn v (fun _ : Fin n => 1)
      ψ hψ.smoothGeneric.1 (normalizedSphericalVector v (fun _ : Fin n => 1)).val M
    calc
      _ = whittakerFunctional v α ψ hψ.smoothGeneric (normalizedSphericalVector v α).val := by
        simp [sphericalWhittaker]
      _ = ∫ u in J, integrand v α ψ (normalizedSphericalVector v α).val u ∂μ :=
        (hM M le_rfl α).symm
      _ = ∫ u in J, W u * monomialValue (E u) (fun i => (α i : ℂ)) ∂μ := by simp only [hW]
      _ = _ := integral_eq_sum_over_finite_fibers μ J hJo.measurableSet E S
        (fun u hu => hf.mem_toFinset.mpr ⟨u,hu,rfl⟩) (fun e => ((IsLocallyConstant.iff_isOpen_fiber.mp hE) e).measurableSet)
        W hWI (fun e => monomialValue e (fun i => (α i : ℂ)))

end Spherical
