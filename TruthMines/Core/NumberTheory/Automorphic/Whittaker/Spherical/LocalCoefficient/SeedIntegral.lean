module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.RawWeight
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.LongestCutoff

/-!
# The finite Jacquet-cutoff integral of the actual transformed seed
-/

@[expose] public section

open Matrix MeasureTheory MeasureTheory.Measure Topology Filter
open scoped Classical

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open LinearAlgebra.GeneralLinear Arith Intertwining Intertwining.Smooth Whittaker.Exhaustion
open Whittaker.Genericity Whittaker.Witness

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) (α : Fin n → ℂˣ) {i j : Fin n}
local notation "Fv" => Place.Completion (Place.fin v)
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

theorem simpleRootToLongest_apply {a b : Fin n} (h : IsSimpleRoot a b) (t : Fv) :
    simpleRootToLongest v h (Multiplicative.ofAdd t) = upperUnipotentRoot h.lt t := rfl

def lowerRootCharacter (ψ : Nv →* ℂˣ) (h : IsSimpleRoot i j) : Multiplicative Fv →* ℂˣ :=
  ψ.comp (simpleRootToLongest v (rev_simple_root h))

private theorem ae_nonzero_unitAdditive : ∀ᵐ x ∂μ, (x : Fv) ≠ 0 := by
  have h0 : (Place.fin v).dx ({0} : Set Fv) = 0 := by
    rw [← (Place.fin v).map_unitsDx,
      Measure.map_apply (Place.fin v).measurableEmbedding_val.measurable (measurableSet_singleton _)]
    simp [Set.preimage,Units.ne_zero]
  rw [ae_iff]
  have hset : {x : Fv | ¬x ≠ 0} = {0} := by ext x; simp
  rw [hset,unitAdditiveHaar,Measure.smul_apply,h0,smul_zero]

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
      if z ∈ OOld then ∫ x, R x * window v x⁻¹ t ∂μ else 0 := by
    change (∫ x, fullSimpleKernel v α h f (w₀*(e (t,z)).val⁻¹) x ∂μ) = _
    by_cases hz : z ∈ OOld
    · rw [ite_eq_left hz]
      apply integral_congr_ae
      filter_upwards [ae_nonzero_unitAdditive v] with x hx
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
      · rw [ite_eq_left ⟨hh,hz⟩,window,Set.indicator_of_mem (he.mp hh)]
      · rw [ite_eq_right (fun h => hh h.1),window,Set.indicator_of_notMem (fun h => hh (he.mpr h))]
    · rw [ite_eq_right hz,← integral_zero _ _]
      apply integral_congr_ae
      filter_upwards [ae_nonzero_unitAdditive v] with x hx
      let a : Fvˣ := Units.mk0 x hx
      have hk := Spherical.simpleKernel_seed_longSplit v α h ψ hopen hψ t z a
      change fullSimpleKernel v α h f (w₀*(e (t,z)).val⁻¹) x =
        (q^v.ord a*r^(-v.ord a)) *
          (if t-x⁻¹∈O ∧ z∈OOld then 1 else 0) at hk
      rw [hk,ite_eq_right (fun h => hz h.2),mul_zero]

  let H : Nv → ℂ := J.indicator (fun u => (ψ u : ℂ) * M.val.val (w₀*u.val⁻¹))
  let Ht : Fv → ℂ := B.indicator (fun t => charVal v χ t * ∫ x, R x * window v x⁻¹ t ∂μ)
  let Hz : Z → ℂ := OOld.indicator (fun _ => 1)

  have hProd (t : Fv) (z : Z) : H (e (t,z)) = Ht t * Hz z := by
    by_cases hz : z∈OOld
    · have hcut : e (t,z) ∈ J ↔ t∈B :=
        longSplit_level_iff_of_integral_base v h' t z hz m
      have hchar : (ψ (e (t,z)) : ℂ) = charVal v χ t := by
        have hmul : e (t,z) = e (0,z)*upperUnipotentRoot h'.lt t := by
          apply Subtype.ext
          change (Spherical.longSplit v h' (t,z)).val =
            (Spherical.longSplit v h' (0,z)).val * (upperUnipotentRoot h'.lt t).val
          rw [Spherical.longSplit_val,Spherical.longSplit_val]
          have h0 : (upperUnipotentRoot h'.lt (0:Fv)).val = 1 := by
            apply Units.ext
            change Matrix.transvection (Fin.rev j) (Fin.rev i) (0:Fv) = 1
            simp
          rw [h0,mul_one]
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
    _ = ∫ t in B, charVal v χ t * (∫ x, R x * window v x⁻¹ t ∂μ) ∂μ := by
      change (∫ t, B.indicator (fun t => charVal v χ t * (∫ x, R x * window v x⁻¹ t ∂μ)) t ∂μ) = _
      apply integral_indicator
      change MeasurableSet {t : Fv | ‖t‖≤v.step^m}
      exact (isClosed_le continuous_norm continuous_const).measurableSet
    _ = _ := character_window_fubini v χ hc hO m R Inv.inv
      (simpleRawWeight_measurable v r) measurable_inv (simpleRawWeight_cutoff_integrable v α h hr m)

end Spherical
