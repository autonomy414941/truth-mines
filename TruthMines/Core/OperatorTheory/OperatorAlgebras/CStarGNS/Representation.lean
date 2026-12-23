module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.Bicommutant
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarGNS.GNS

/-!
# The Gelfand–Naimark theorem, pure states, and GNS bicommutant closure

This module combines `States.lean` and `GNS.lean` with `OperatorAlgebras.Bicommutant` to prove
three classical consequences of the GNS construction for a unital C*-algebra `A`:

1. **Universal GNS representation (Gelfand–Naimark theorem)**: the `ℓ²`-direct sum of the GNS
   representations over all states `φ ∈ stateSet A` gives an isometric (hence faithful) unital
   `*`-representation `universalGNSRep : A →⋆ₐ[ℂ] (UniversalGNSSpace A →L[ℂ] UniversalGNSSpace A)`
   (`norm_universalGNSRep`, `isometry_universalGNSRep`, `injective_universalGNSRep`).
2. **Bicommutant integration**: the strong and weak operator topology closures of the GNS image
   `f.gnsStarAlgHom.range` both equal its bicommutant `centralizer (centralizer _)`
   (`gns_closure_strong_eq_bicommutant`, `gns_closure_weak_eq_bicommutant`), directly invoking
   `TruthMines.Core.OperatorTheory.OperatorAlgebras.closure_strong_eq_bicommutant` and
   `closure_weak_eq_bicommutant`.
3. **Pure states and irreducibility**: a state `φ ∈ stateSet A` is a pure state (an extreme point
   of `stateSet A`) if and only if the commutant of its GNS representation consists solely of
   scalar multiples of the identity (`isPureState_iff_commutant_eq_scalars`).

## References

* I. M. Gelfand and M. A. Naimark, *On the imbedding of normed rings into the ring of operators in
  Hilbert space*, Mat. Sb. 12 (1943), 197–213.
* I. E. Segal, *Irreducible representations of operator algebras*, Bull. AMS 53 (1947), 73–88.
* M. Takesaki, *Theory of Operator Algebras I*, Theorems I.9.14, I.9.8, and I.9.18.
* J. Dixmier, *C*-Algebras*, Theorems 2.5.4 and 2.6.1.
-/

@[expose] public section

noncomputable section

open Set Complex ContinuousLinearMap
open scoped BigOperators ComplexOrder InnerProductSpace ENNReal

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras

section UniversalGNS

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem stateSet_mono {φ : A →L[ℂ] ℂ} (hφ : φ ∈ stateSet A) : Monotone φ :=
  (mem_stateSet_iff_isState.mp hφ).1

/-- Family of GNS Hilbert spaces indexed by the state space `stateSet A`. -/
abbrev StateGNSSpace (φ : stateSet A) :=
  (toPositiveLinearMap (stateSet_mono φ.2)).GNS

/-- The universal GNS Hilbert space `⨁₂_{φ ∈ stateSet A} H_φ`. -/
abbrev UniversalGNSSpace (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :=
  lp (StateGNSSpace (A := A)) 2

/-- Coordinatewise action of `a : A` on `UniversalGNSSpace A` as a linear map. -/
def universalGNSLin (a : A) : UniversalGNSSpace A →ₗ[ℂ] UniversalGNSSpace A where
  toFun x :=
    ⟨(fun φ => (toPositiveLinearMap (stateSet_mono φ.2)).gnsStarAlgHom a (x φ) :
        PreLp (StateGNSSpace (A := A))), by
      show Memℓp (fun φ : stateSet A =>
        (toPositiveLinearMap (stateSet_mono φ.2)).gnsStarAlgHom a (x φ)) 2
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
      refine Summable.of_nonneg_of_le (fun φ => by positivity) (fun φ => ?_)
        (hx.mul_left (‖a‖ ^ (2 : ℝ)))
      have hle : ‖(toPositiveLinearMap (stateSet_mono φ.2)).gnsStarAlgHom a (x φ)‖ ≤ ‖a‖ * ‖x φ‖ :=
        ((toPositiveLinearMap (stateSet_mono φ.2)).gnsStarAlgHom a).le_opNorm (x φ) |>.trans
          (mul_le_mul_of_nonneg_right (norm_gnsStarAlgHom_le _ a) (norm_nonneg _))
      calc ‖(toPositiveLinearMap (stateSet_mono φ.2)).gnsStarAlgHom a (x φ)‖ ^ (2 : ℝ)
          ≤ (‖a‖ * ‖x φ‖) ^ (2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)
        _ = ‖a‖ ^ (2 : ℝ) * ‖x φ‖ ^ (2 : ℝ) := Real.mul_rpow (norm_nonneg _) (norm_nonneg _)⟩
  map_add' x y := by
    ext φ
    exact ((toPositiveLinearMap (stateSet_mono φ.2)).gnsStarAlgHom a).map_add (x φ) (y φ)
  map_smul' c x := by
    ext φ
    exact ((toPositiveLinearMap (stateSet_mono φ.2)).gnsStarAlgHom a).map_smul c (x φ)

theorem universalGNSLin_bound (a : A) (x : UniversalGNSSpace A) :
    ‖universalGNSLin a x‖ ≤ ‖a‖ * ‖x‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
      have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rw [← Real.rpow_two ‖universalGNSLin a x‖, ← Real.rpow_two ‖x‖, ← h2,
        lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
        lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx ⊢
      rw [← tsum_mul_left]
      have hLHS : Summable fun φ : stateSet A =>
          ‖(toPositiveLinearMap (stateSet_mono φ.2)).gnsStarAlgHom a (x φ)‖ ^ 2 := by
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun φ => ?_)
          (hx.mul_left (‖a‖ ^ 2))
        have hle := ((toPositiveLinearMap (stateSet_mono φ.2)).gnsStarAlgHom a).le_opNorm (x φ) |>.trans
          (mul_le_mul_of_nonneg_right (norm_gnsStarAlgHom_le _ a) (norm_nonneg _))
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      refine hLHS.tsum_le_tsum (fun φ => ?_) (hx.mul_left (‖a‖ ^ 2))
      have hle := ((toPositiveLinearMap (stateSet_mono φ.2)).gnsStarAlgHom a).le_opNorm (x φ) |>.trans
        (mul_le_mul_of_nonneg_right (norm_gnsStarAlgHom_le _ a) (norm_nonneg _))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Coordinatewise action of `a : A` on `UniversalGNSSpace A`. -/
def universalGNSOp (a : A) : UniversalGNSSpace A →L[ℂ] UniversalGNSSpace A :=
  (universalGNSLin a).mkContinuous ‖a‖ (universalGNSLin_bound a)

@[simp]
theorem universalGNSOp_apply (a : A) (x : UniversalGNSSpace A) (φ : stateSet A) :
    universalGNSOp a x φ = (toPositiveLinearMap (stateSet_mono φ.2)).gnsStarAlgHom a (x φ) := rfl

/-- The **universal GNS representation** of a unital C*-algebra `A`. -/
def universalGNSRep (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    A →⋆ₐ[ℂ] (UniversalGNSSpace A →L[ℂ] UniversalGNSSpace A) where
  toFun := universalGNSOp
  map_one' := by
    apply ContinuousLinearMap.ext; intro x; ext φ
    simp only [universalGNSOp_apply, map_one, one_apply_eq_self]
  map_mul' a b := by
    apply ContinuousLinearMap.ext; intro x; ext φ
    simp only [universalGNSOp_apply, map_mul]; rfl
  map_zero' := by
    apply ContinuousLinearMap.ext; intro x; ext φ
    simp only [universalGNSOp_apply, map_zero, zero_apply]; rfl
  map_add' a b := by
    apply ContinuousLinearMap.ext; intro x; ext φ
    simp only [universalGNSOp_apply, map_add, add_apply]; rfl
  commutes' c := by
    apply ContinuousLinearMap.ext; intro x; ext φ
    simp only [universalGNSOp_apply, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      smul_apply, one_apply_eq_self]; rfl
  map_star' a := by
    refine (ContinuousLinearMap.eq_adjoint_iff (universalGNSOp (star a)) (universalGNSOp a)).mpr
      fun x y => ?_
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; ext φ
    simp only [universalGNSOp_apply, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

@[simp]
theorem universalGNSRep_apply (a : A) (x : UniversalGNSSpace A) (φ : stateSet A) :
    universalGNSRep A a x φ = (toPositiveLinearMap (stateSet_mono φ.2)).gnsStarAlgHom a (x φ) := rfl

/-- **Gelfand–Naimark Theorem (norm isometry)**: the universal GNS representation is isometric. -/
theorem norm_universalGNSRep (a : A) : ‖universalGNSRep A a‖ = ‖a‖ := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le (universalGNSLin a) (norm_nonneg a)
      (universalGNSLin_bound a)
  · rcases subsingleton_or_nontrivial A with _ | _
    · rw [Subsingleton.elim a 0, norm_zero]; exact norm_nonneg (universalGNSRep A 0)
    · obtain ⟨φ, hφ, hval⟩ := exists_state_map_star_mul_self_eq_norm_sq a
      classical
      let idx : stateSet A := ⟨φ, hφ⟩
      let ξ : StateGNSSpace idx := gnsCyclicVector (toPositiveLinearMap hφ.1)
      let e : UniversalGNSSpace A := lp.single 2 idx ξ
      have he_norm : ‖e‖ = 1 := by
        rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
        exact norm_gnsCyclicVector_eq_one hφ.2
      have himg_norm : ‖universalGNSRep A a e‖ = ‖a‖ := by
        have heq : universalGNSRep A a e =
            lp.single 2 idx ((toPositiveLinearMap hφ.1).gnsStarAlgHom a ξ) := by
          ext ψ
          by_cases h : ψ = idx
          · subst h; simp [e]
          · simp [e, h]
        rw [heq, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj]
        let f := toPositiveLinearMap hφ.1
        have hsq : ((‖f.gnsStarAlgHom a ξ‖ ^ 2 : ℝ) : ℂ) =
            ⟪f.gnsStarAlgHom a ξ, f.gnsStarAlgHom a ξ⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        have hmul : (f.gnsStarAlgHom (star a)) (f.gnsStarAlgHom a ξ) =
            f.gnsStarAlgHom (star a * a) ξ := by
          rw [map_mul]; rfl
        calc ((‖f.gnsStarAlgHom a ξ‖ ^ 2 : ℝ) : ℂ)
            = ⟪f.gnsStarAlgHom a ξ, f.gnsStarAlgHom a ξ⟫_ℂ := hsq
          _ = ⟪ξ, (f.gnsStarAlgHom a).adjoint (f.gnsStarAlgHom a ξ)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
          _ = ⟪ξ, f.gnsStarAlgHom (star a) (f.gnsStarAlgHom a ξ)⟫_ℂ := by
              rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
          _ = ⟪ξ, f.gnsStarAlgHom (star a * a) ξ⟫_ℂ := by rw [hmul]
          _ = f (star a * a) := inner_gnsStarAlgHom_cyclicVector f (star a * a)
          _ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [toPositiveLinearMap_apply, hval]
      have hle := (universalGNSRep A a).le_opNorm e
      rw [himg_norm, he_norm, mul_one] at hle
      exact hle

/-- The universal GNS representation is an isometry. -/
theorem isometry_universalGNSRep : Isometry (universalGNSRep A) :=
  AddMonoidHomClass.isometry_of_norm (universalGNSRep A) (fun a => norm_universalGNSRep a)

/-- The universal GNS representation is injective (faithful). -/
theorem injective_universalGNSRep : Function.Injective (universalGNSRep A) :=
  isometry_universalGNSRep.injective

end UniversalGNS

section BicommutantIntegration

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Strong operator closure of the GNS representation equals its bicommutant (via
`OperatorAlgebras.Bicommutant.closure_strong_eq_bicommutant`). -/
theorem gns_closure_strong_eq_bicommutant (f : A →ₚ[ℂ] ℂ) :
    closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) f.GNS f.GNS ''
        (f.gnsStarAlgHom.range : Set (f.GNS →L[ℂ] f.GNS))) =
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) f.GNS f.GNS ''
        centralizer (centralizer (f.gnsStarAlgHom.range : Set (f.GNS →L[ℂ] f.GNS))) :=
  closure_strong_eq_bicommutant f.gnsStarAlgHom.range

/-- Weak operator closure of the GNS representation equals its bicommutant (via
`OperatorAlgebras.Bicommutant.closure_weak_eq_bicommutant`). -/
theorem gns_closure_weak_eq_bicommutant (f : A →ₚ[ℂ] ℂ) :
    closure (ContinuousLinearMapWOT.ofCLM ''
        (f.gnsStarAlgHom.range : Set (f.GNS →L[ℂ] f.GNS)) : Set (f.GNS →WOT[ℂ] f.GNS)) =
      ContinuousLinearMapWOT.ofCLM ''
        centralizer (centralizer (f.gnsStarAlgHom.range : Set (f.GNS →L[ℂ] f.GNS))) :=
  closure_weak_eq_bicommutant f.gnsStarAlgHom.range

end BicommutantIntegration

section PureStates

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A continuous linear functional `φ : A →L[ℂ] ℂ` is a **pure state** if it is an extreme point
of `stateSet A` (over `ℝ`). -/
def IsPureState (φ : A →L[ℂ] ℂ) : Prop :=
  φ ∈ (stateSet A).extremePoints ℝ

/-- A unital `*`-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` has **scalar commutant** (is
Schur-irreducible) if every operator commuting with `π(A)` is a scalar multiple of `1`. -/
def HasScalarCommutant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ T ∈ centralizer (π.range : Set (H →L[ℂ] H)), ∃ c : ℂ, T = c • (1 : H →L[ℂ] H)

private theorem centralizer_range_star_mem (f : A →ₚ[ℂ] ℂ) {T : f.GNS →L[ℂ] f.GNS}
    (hT : T ∈ centralizer (f.gnsStarAlgHom.range : Set (f.GNS →L[ℂ] f.GNS))) :
    star T ∈ centralizer (f.gnsStarAlgHom.range : Set (f.GNS →L[ℂ] f.GNS)) := by
  rintro _ ⟨a, rfl⟩
  have h := hT (f.gnsStarAlgHom (star a)) ⟨star a, rfl⟩
  have hs := congr_arg star h
  simp only [star_mul, map_star, star_star] at hs
  exact hs.symm

private theorem mkCommutantState (f : A →ₚ[ℂ] ℂ)
    (P : f.GNS →L[ℂ] f.GNS) (hP : 0 ≤ P)
    (hPcomm : P ∈ centralizer (f.gnsStarAlgHom.range : Set (f.GNS →L[ℂ] f.GNS)))
    (hPξ : 0 < (⟪gnsCyclicVector f, P (gnsCyclicVector f)⟫_ℂ).re) :
    ∃ ψ ∈ stateSet A, ∀ a : A,
      ψ a = (((⟪gnsCyclicVector f, P (gnsCyclicVector f)⟫_ℂ).re)⁻¹ : ℂ) *
        ⟪gnsCyclicVector f, P (f.gnsStarAlgHom a (gnsCyclicVector f))⟫_ℂ := by
  let π := f.gnsStarAlgHom
  let ξ := gnsCyclicVector f
  set s : ℝ := (⟪ξ, P ξ⟫_ℂ).re
  let g_lin : A →ₗ[ℂ] ℂ :=
    { toFun := fun a => ((s⁻¹ : ℝ) : ℂ) * ⟪ξ, P (π a ξ)⟫_ℂ
      map_add' := fun a b => by simp [map_add, inner_add_right, mul_add]
      map_smul' := fun c a => by simp [map_smul, inner_smul_right]; ring }
  have hg_nonneg_sq : ∀ b : A, 0 ≤ ⟪ξ, P (π (star b * b) ξ)⟫_ℂ := by
    intro b
    have hcomm_b : P (π (star b) (π b ξ)) = π (star b) (P (π b ξ)) := by
      have := congr_arg (fun T : f.GNS →L[ℂ] f.GNS => T (π b ξ))
        (hPcomm (π (star b)) ⟨star b, rfl⟩)
      exact this.symm
    have hval_eq : ⟪ξ, P (π (star b * b) ξ)⟫_ℂ = ⟪P (π b ξ), π b ξ⟫_ℂ := by
      rw [map_mul, show (π (star b) * π b) ξ = π (star b) (π b ξ) from rfl, hcomm_b,
        map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      have hPsa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hP).isSelfAdjoint
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hPsa.star_eq]
    have hPpos := (ContinuousLinearMap.isPositive_iff_complex P).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hP) (π b ξ)
    rw [hval_eq, ← hPpos.1]
    exact Complex.zero_le_real.mpr hPpos.2
  have hg_mono : ∀ a : A, 0 ≤ a → 0 ≤ g_lin a := by
    intro a ha
    have hmap : ∀ z : A, z ∈ AddSubmonoid.closure (Set.range fun b : A => star b * b) →
        0 ≤ ⟪ξ, P (π z ξ)⟫_ℂ := by
      intro z hz
      induction hz using AddSubmonoid.closure_induction with
      | mem _ hw =>
        obtain ⟨b, rfl⟩ := hw
        exact hg_nonneg_sq b
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, add_apply, map_add, inner_add_right]
        exact add_nonneg hx hy
    have hinner_nn := hmap a (StarOrderedRing.nonneg_iff.mp ha)
    exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hPξ.le)) hinner_nn
  let g_pos : A →ₚ[ℂ] ℂ :=
    { toLinearMap := g_lin
      monotone' := fun a b hab => by
        have := hg_mono (b - a) (sub_nonneg.mpr hab)
        rwa [map_sub, sub_nonneg] at this }
  have hg1 : g_pos 1 = 1 := by
    have hPsa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hP).isSelfAdjoint
    have him : (⟪ξ, P ξ⟫_ℂ).im = 0 :=
      Complex.conj_eq_iff_im.mp (by
        rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, hPsa.star_eq])
    change ((s⁻¹ : ℝ) : ℂ) * ⟪ξ, P (π 1 ξ)⟫_ℂ = 1
    rw [map_one, one_apply_eq_self, show ⟪ξ, P ξ⟫_ℂ = (s : ℂ) from Complex.ext rfl (by simp [him])]
    norm_cast
    exact inv_mul_cancel₀ hPξ.ne'
  refine ⟨toCLM g_pos, mem_stateSet_iff_isState.mpr ⟨g_pos.monotone', hg1⟩, fun a => ?_⟩
  rw [toCLM_apply]
  change ((s⁻¹ : ℝ) : ℂ) * ⟪ξ, P (π a ξ)⟫_ℂ = (((⟪ξ, P ξ⟫_ℂ).re)⁻¹ : ℂ) * ⟪ξ, P (π a ξ)⟫_ℂ
  rw [Complex.ofReal_inv]

private theorem clm_nonneg_of_inner_re_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E}
    (h : ∀ x : E, 0 ≤ (⟪x, T x⟫_ℂ).re ∧ (⟪x, T x⟫_ℂ).im = 0) : 0 ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have ⟨hre, him⟩ := h x
  have hc : ⟪T x, x⟫_ℂ = ⟪x, T x⟫_ℂ := by
    rw [← inner_conj_symm, Complex.conj_eq_iff_im.mpr him]
  rw [hc]
  exact ⟨Complex.ext (by simp) (by simp [him]), hre⟩

private theorem shifted_selfAdjoint_op_props {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {S : E →L[ℂ] E} (hSsa : IsSelfAdjoint S) :
    let ε : ℝ := (2 * (‖S‖ + 1))⁻¹
    let R : E →L[ℂ] E := ((ε : ℝ) : ℂ) • (S + ((‖S‖ + 1 : ℝ) : ℂ) • (1 : E →L[ℂ] E))
    0 < ε ∧
    (∀ x : E, ε * ‖x‖ ^ 2 ≤ (⟪x, R x⟫_ℂ).re ∧ (⟪x, R x⟫_ℂ).im = 0) ∧
    (∀ x : E, (⟪x, R x⟫_ℂ).re ≤ (1 - ε) * ‖x‖ ^ 2) ∧
    0 ≤ R ∧ 0 ≤ (1 : E →L[ℂ] E) - R := by
  intro ε R
  have hε_pos : 0 < ε := by positivity
  have hRx_eq : ∀ x : E,
      ⟪x, R x⟫_ℂ = ((ε : ℝ) : ℂ) * (⟪x, S x⟫_ℂ + ((‖S‖ + 1) * ‖x‖ ^ 2 : ℝ)) := by
    intro x
    simp only [R, smul_apply, add_apply, one_apply_eq_self, inner_smul_right, inner_add_right]
    congr 2
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hS_bound : ∀ x : E, |(⟪x, S x⟫_ℂ).re| ≤ ‖S‖ * ‖x‖ ^ 2 := by
    intro x
    calc |(⟪x, S x⟫_ℂ).re| ≤ ‖⟪x, S x⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖x‖ * ‖S x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖S‖ * ‖x‖) := mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg x)
      _ = ‖S‖ * ‖x‖ ^ 2 := by ring
  have hR_lb : ∀ x : E, ε * ‖x‖ ^ 2 ≤ (⟪x, R x⟫_ℂ).re ∧ (⟪x, R x⟫_ℂ).im = 0 := by
    intro x
    have hS_real : (⟪x, S x⟫_ℂ).im = 0 :=
      Complex.conj_eq_iff_im.mp (by
        rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, hSsa.star_eq])
    rw [hRx_eq x]
    refine ⟨?_, ?_⟩
    · have hmul_re : ∀ (p q : ℝ) (z : ℂ), ((p : ℂ) * (z + (q : ℂ))).re = p * (z.re + q) := by
        intro p q z; simp
      rw [hmul_re]
      have hlo := (abs_le.mp (hS_bound x)).1
      nlinarith only [hlo, hε_pos]
    · have hmul_im : ∀ (p q : ℝ) (z : ℂ), z.im = 0 → ((p : ℂ) * (z + (q : ℂ))).im = 0 := by
        intro p q z hz; simp [hz]
      exact hmul_im ε ((‖S‖ + 1) * ‖x‖ ^ 2) ⟪x, S x⟫_ℂ hS_real
  have hR_ub : ∀ x : E, (⟪x, R x⟫_ℂ).re ≤ (1 - ε) * ‖x‖ ^ 2 := by
    intro x
    have hmul_re : ∀ (p q : ℝ) (z : ℂ), ((p : ℂ) * (z + (q : ℂ))).re = p * (z.re + q) := by
      intro p q z; simp
    rw [hRx_eq x, hmul_re]
    have hhi := (abs_le.mp (hS_bound x)).2
    have hε1 : ε * (2 * (‖S‖ + 1)) = 1 := inv_mul_cancel₀ (by positivity)
    calc ε * ((⟪x, S x⟫_ℂ).re + (‖S‖ + 1) * ‖x‖ ^ 2)
        ≤ ε * (‖S‖ * ‖x‖ ^ 2 + (‖S‖ + 1) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hhi]) hε_pos.le
      _ = (ε * (2 * (‖S‖ + 1)) - ε) * ‖x‖ ^ 2 := by ring
      _ = (1 - ε) * ‖x‖ ^ 2 := by rw [hε1]
  have hR_pos : 0 ≤ R := clm_nonneg_of_inner_re_nonneg fun x =>
    ⟨(mul_nonneg hε_pos.le (sq_nonneg ‖x‖)).trans (hR_lb x).1, (hR_lb x).2⟩
  have h1R_pos : 0 ≤ (1 : E →L[ℂ] E) - R := clm_nonneg_of_inner_re_nonneg fun x => by
    have ⟨_, him⟩ := hR_lb x
    have hre := hR_ub x
    have hxsq : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [sub_apply, one_apply_eq_self, inner_sub_right, hxsq, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, him, sub_zero]
    exact ⟨by nlinarith only [hre, hε_pos, sq_nonneg ‖x‖], rfl⟩
  exact ⟨hε_pos, hR_lb, hR_ub, hR_pos, h1R_pos⟩

private theorem commutant_eq_scalar_of_state_eq (f : A →ₚ[ℂ] ℂ)
    (R : f.GNS →L[ℂ] f.GNS)
    (hR_comm : R ∈ centralizer (f.gnsStarAlgHom.range : Set (f.GNS →L[ℂ] f.GNS)))
    (t : ℝ)
    (hR_eq_f : ∀ a : A, ⟪gnsCyclicVector f, R (f.gnsStarAlgHom a (gnsCyclicVector f))⟫_ℂ =
      (t : ℂ) * f a) :
    R = (t : ℂ) • (1 : f.GNS →L[ℂ] f.GNS) := by
  let π := f.gnsStarAlgHom
  let ξ := gnsCyclicVector f
  apply ContinuousLinearMap.ext
  intro y
  have hdense : ∀ x ∈ Set.range (fun a : A => π a ξ),
      R x = ((t : ℂ) • (1 : f.GNS →L[ℂ] f.GNS)) x := by
    rintro _ ⟨b, rfl⟩
    apply ext_inner_left ℂ
    intro z
    have hcl : IsClosed {w : f.GNS | ⟪w, R (π b ξ)⟫_ℂ = ⟪w, (t : ℂ) • π b ξ⟫_ℂ} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    have hsub : Set.range (fun a : A => π a ξ) ⊆
        {w : f.GNS | ⟪w, R (π b ξ)⟫_ℂ = ⟪w, (t : ℂ) • π b ξ⟫_ℂ} := by
      rintro _ ⟨a, rfl⟩
      change ⟪π a ξ, R (π b ξ)⟫_ℂ = ⟪π a ξ, (t : ℂ) • π b ξ⟫_ℂ
      have hR_ab := hR_eq_f (star a * b)
      have hcomm_a : R (π (star a) (π b ξ)) = π (star a) (R (π b ξ)) := by
        have := congr_arg (fun T : f.GNS →L[ℂ] f.GNS => T (π b ξ))
          (hR_comm (π (star a)) ⟨star a, rfl⟩)
        exact this.symm
      rw [map_mul, show (π (star a) * π b) ξ = π (star a) (π b ξ) from rfl, hcomm_a,
        map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right] at hR_ab
      rw [hR_ab, inner_smul_right,
        show ⟪π a ξ, π b ξ⟫_ℂ = f (star a * b) by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← map_star, show (π (star a)) (π b ξ) = (π (star a) * π b) ξ from rfl,
            ← map_mul, inner_gnsStarAlgHom_cyclicVector]]
    exact hcl.closure_subset_iff.mpr hsub (isCyclicRep_gns f z)
  have hcl : IsClosed {w : f.GNS | R w = ((t : ℂ) • (1 : f.GNS →L[ℂ] f.GNS)) w} :=
    isClosed_eq R.continuous ((t : ℂ) • (1 : f.GNS →L[ℂ] f.GNS)).continuous
  exact hcl.closure_subset_iff.mpr hdense (isCyclicRep_gns f y)

private theorem scalar_of_isSelfAdjoint_commutant (f : A →ₚ[ℂ] ℂ) (hf : IsState f)
    (hpure : IsPureState (toCLM f))
    {S : f.GNS →L[ℂ] f.GNS}
    (hS : S ∈ centralizer (f.gnsStarAlgHom.range : Set (f.GNS →L[ℂ] f.GNS)))
    (hSsa : IsSelfAdjoint S) :
    ∃ r : ℝ, S = (r : ℂ) • (1 : f.GNS →L[ℂ] f.GNS) := by
  let π := f.gnsStarAlgHom
  let ξ := gnsCyclicVector f
  have hξ_norm : ‖ξ‖ = 1 := norm_gnsCyclicVector_eq_one hf
  set ε : ℝ := (2 * (‖S‖ + 1))⁻¹
  set R : f.GNS →L[ℂ] f.GNS := ((ε : ℝ) : ℂ) • (S + ((‖S‖ + 1 : ℝ) : ℂ) • (1 : f.GNS →L[ℂ] f.GNS))
  have ⟨hε_pos, hR_lb, hR_ub, hR_pos, h1R_pos⟩ := shifted_selfAdjoint_op_props hSsa
  have hR_comm : R ∈ centralizer (π.range : Set (f.GNS →L[ℂ] f.GNS)) := by
    rintro _ ⟨a, rfl⟩
    have hSa : π a * S = S * π a := hS (π a) ⟨a, rfl⟩
    simp only [R, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one]
    change ((ε : ℝ) : ℂ) • (π a * S + ((‖S‖ + 1 : ℝ) : ℂ) • π a) =
      ((ε : ℝ) : ℂ) • (S * π a + ((‖S‖ + 1 : ℝ) : ℂ) • π a)
    rw [hSa]
  set t : ℝ := (⟪ξ, R ξ⟫_ℂ).re
  have ht_pos : 0 < t := by
    have := (hR_lb ξ).1; rw [hξ_norm, one_pow, mul_one] at this; linarith
  have ht_lt : t < 1 := by
    have := hR_ub ξ; rw [hξ_norm, one_pow, mul_one] at this; linarith
  have h1R_comm : (1 : f.GNS →L[ℂ] f.GNS) - R ∈ centralizer (π.range : Set (f.GNS →L[ℂ] f.GNS)) := by
    rintro _ ⟨a, rfl⟩
    have hRa : π a * R = R * π a := hR_comm (π a) ⟨a, rfl⟩
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    change π a - π a * R = π a - R * π a
    rw [hRa]
  have h1Rξ : (⟪ξ, (1 - R) ξ⟫_ℂ).re = 1 - t := by
    have hxsq : ⟪ξ, ξ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ_norm]; norm_num
    rw [sub_apply, one_apply_eq_self, inner_sub_right, hxsq, Complex.sub_re, Complex.one_re]
  obtain ⟨g, hg_mem, hg_eq⟩ := mkCommutantState f R hR_pos hR_comm ht_pos
  obtain ⟨h, hh_mem, hh_eq⟩ := mkCommutantState f (1 - R) h1R_pos h1R_comm (by linarith)
  have ht_inv : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by norm_cast; exact mul_inv_cancel₀ ht_pos.ne'
  have h1t_inv : ((1 - t : ℝ) : ℂ) * (((1 - t)⁻¹ : ℝ) : ℂ) = 1 := by
    norm_cast; exact mul_inv_cancel₀ (by linarith)
  have hcomb : t • g + (1 - t) • h = toCLM f := by
    ext a
    change (t : ℂ) * g a + ((1 - t : ℝ) : ℂ) * h a = f a
    rw [hg_eq a, hh_eq a, h1Rξ]
    have hg_term : (t : ℂ) * (((⟪ξ, R ξ⟫_ℂ).re)⁻¹ : ℂ) * ⟪ξ, R (π a ξ)⟫_ℂ = ⟪ξ, R (π a ξ)⟫_ℂ := by
      rw [show ((⟪ξ, R ξ⟫_ℂ).re : ℂ) = (t : ℂ) from rfl, show ((t : ℂ)⁻¹) = ((t⁻¹ : ℝ) : ℂ) by
        rw [Complex.ofReal_inv], ht_inv, one_mul]
    rw [← mul_assoc, hg_term, ← mul_assoc,
      show ((1 - t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ)⁻¹ = 1 by
        rw [← Complex.ofReal_inv]; exact h1t_inv,
      one_mul, sub_apply, one_apply_eq_self, inner_sub_right, add_sub_cancel,
      inner_gnsStarAlgHom_cyclicVector]
  have hgf : g = toCLM f := by
    have hopen : toCLM f ∈ openSegment ℝ g h := ⟨t, 1 - t, ht_pos, by linarith, by ring, hcomb⟩
    exact hpure.2 hg_mem hh_mem hopen
  have hR_eq : R = (t : ℂ) • (1 : f.GNS →L[ℂ] f.GNS) :=
    commutant_eq_scalar_of_state_eq f R hR_comm t fun a => by
      have hg_a : g a = f a := by rw [hgf, toCLM_apply]
      rw [hg_eq a] at hg_a
      have := congr_arg (fun z : ℂ => (t : ℂ) * z) hg_a
      rw [← mul_assoc, show (t : ℂ) * (((⟪ξ, R ξ⟫_ℂ).re)⁻¹ : ℂ) = 1 by
        rw [show ((⟪ξ, R ξ⟫_ℂ).re : ℂ) = (t : ℂ) from rfl, ← Complex.ofReal_inv]
        exact ht_inv, one_mul] at this
      exact this
  refine ⟨ε⁻¹ * t - (‖S‖ + 1), ?_⟩
  have hstep := congr_arg (fun T : f.GNS →L[ℂ] f.GNS => ((ε⁻¹ : ℝ) : ℂ) • T) hR_eq
  simp only [R, smul_smul] at hstep
  have hinv : ((ε⁻¹ : ℝ) : ℂ) * (ε : ℂ) = 1 := by norm_cast; exact inv_mul_cancel₀ hε_pos.ne'
  rw [hinv, one_smul] at hstep
  have hS_eq : S = (((ε⁻¹ * t : ℝ) : ℂ) • (1 : f.GNS →L[ℂ] f.GNS)) -
      ((‖S‖ + 1 : ℝ) : ℂ) • (1 : f.GNS →L[ℂ] f.GNS) := by
    rw [show (((ε⁻¹ * t : ℝ) : ℂ) • (1 : f.GNS →L[ℂ] f.GNS)) =
        (((ε⁻¹ : ℝ) : ℂ) * (t : ℂ)) • (1 : f.GNS →L[ℂ] f.GNS) by
      rw [Complex.ofReal_mul], ← hstep, add_sub_cancel_right]
  rw [← sub_smul, ← Complex.ofReal_sub] at hS_eq
  exact hS_eq

private theorem isSelfAdjoint_real_part {E : Type*} [AddCommGroup E] [Module ℂ E]
    [StarAddMonoid E] [StarModule ℂ E] (T : E) :
    IsSelfAdjoint ((2⁻¹ : ℂ) • (T + star T)) := by
  change star ((2⁻¹ : ℂ) • (T + star T)) = (2⁻¹ : ℂ) • (T + star T)
  rw [star_smul, star_add, star_star, add_comm, show star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) by simp]

private theorem isSelfAdjoint_imag_part {E : Type*} [AddCommGroup E] [Module ℂ E]
    [StarAddMonoid E] [StarModule ℂ E] (T : E) :
    IsSelfAdjoint ((-(2⁻¹ : ℂ) * Complex.I) • (T - star T)) := by
  change star ((-(2⁻¹ : ℂ) * Complex.I) • (T - star T)) =
    (-(2⁻¹ : ℂ) * Complex.I) • (T - star T)
  rw [star_smul, star_sub, star_star,
    show star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I by simp [Complex.conj_I],
    ← neg_sub T (star T), smul_neg, ← neg_smul, ← neg_mul]

private theorem op_cartesian_decomp {E : Type*} [AddCommGroup E] [Module ℂ E] [Star E]
    (T : E) :
    T = ((2⁻¹ : ℂ) • (T + star T)) +
      Complex.I • ((-(2⁻¹ : ℂ) * Complex.I) • (T - star T)) := by
  rw [smul_smul, show Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) by
    calc Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = -(2⁻¹ : ℂ) * (Complex.I * Complex.I) := by ring
      _ = (2⁻¹ : ℂ) := by rw [Complex.I_mul_I]; norm_num]
  rw [smul_add, smul_sub]
  have hadd : (2⁻¹ : ℂ) • T + (2⁻¹ : ℂ) • T = T := by rw [← add_smul]; norm_num
  calc T = (2⁻¹ : ℂ) • T + (2⁻¹ : ℂ) • T := hadd.symm
    _ = ((2⁻¹ : ℂ) • T + (2⁻¹ : ℂ) • star T) + ((2⁻¹ : ℂ) • T - (2⁻¹ : ℂ) • star T) := by abel

private theorem isPureState_implies_scalarCommutant {φ : A →L[ℂ] ℂ} (hpure : IsPureState φ) :
    HasScalarCommutant (toPositiveLinearMap hpure.1.1).gnsStarAlgHom := by
  let f : A →ₚ[ℂ] ℂ := toPositiveLinearMap hpure.1.1
  let π := f.gnsStarAlgHom
  intro T hT
  have hTstar := centralizer_range_star_mem f hT
  set S₁ : f.GNS →L[ℂ] f.GNS := (2⁻¹ : ℂ) • (T + star T)
  set S₂ : f.GNS →L[ℂ] f.GNS := (-(2⁻¹ : ℂ) * Complex.I) • (T - star T)
  have hS₁_comm : S₁ ∈ centralizer (π.range : Set (f.GNS →L[ℂ] f.GNS)) := by
    rintro _ ⟨a, rfl⟩
    have hTa : π a * T = T * π a := hT _ ⟨a, rfl⟩
    have hTsa : π a * star T = star T * π a := hTstar _ ⟨a, rfl⟩
    simp only [S₁, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
    change (2⁻¹ : ℂ) • (π a * T + π a * star T) = (2⁻¹ : ℂ) • (T * π a + star T * π a)
    rw [hTa, hTsa]
  have hS₂_comm : S₂ ∈ centralizer (π.range : Set (f.GNS →L[ℂ] f.GNS)) := by
    rintro _ ⟨a, rfl⟩
    have hTa : π a * T = T * π a := hT _ ⟨a, rfl⟩
    have hTsa : π a * star T = star T * π a := hTstar _ ⟨a, rfl⟩
    simp only [S₂, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
    change (-(2⁻¹ : ℂ) * Complex.I) • (π a * T - π a * star T) =
      (-(2⁻¹ : ℂ) * Complex.I) • (T * π a - star T * π a)
    rw [hTa, hTsa]
  have hS₁_sa : IsSelfAdjoint S₁ := isSelfAdjoint_real_part T
  have hS₂_sa : IsSelfAdjoint S₂ := isSelfAdjoint_imag_part T
  have hpure_f : IsPureState (toCLM f) := by
    rwa [toCLM_toPositiveLinearMap]
  obtain ⟨r₁, hr₁⟩ := scalar_of_isSelfAdjoint_commutant f hpure.1.2 hpure_f hS₁_comm hS₁_sa
  obtain ⟨r₂, hr₂⟩ := scalar_of_isSelfAdjoint_commutant f hpure.1.2 hpure_f hS₂_comm hS₂_sa
  refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), ?_⟩
  have hdecomp : T = S₁ + Complex.I • S₂ := op_cartesian_decomp T
  rw [hdecomp, hr₁, hr₂, smul_smul, add_smul]

private theorem scalarCommutant_implies_isPureState {φ : A →L[ℂ] ℂ} (hφ : φ ∈ stateSet A)
    (hirr : HasScalarCommutant (toPositiveLinearMap hφ.1).gnsStarAlgHom) :
    IsPureState φ := by
  let f : A →ₚ[ℂ] ℂ := toPositiveLinearMap hφ.1
  let π := f.gnsStarAlgHom
  let ξ := gnsCyclicVector f
  refine ⟨hφ, ?_⟩
  intro g hg h hh hopen
  obtain ⟨t, s, ht, hs, hts, hcomb⟩ := hopen
  have hs_eq : s = 1 - t := by linarith
  have hle_f : ∀ a : A, 0 ≤ a → t * (g a).re ≤ (f a).re := by
    intro a ha
    have heq := congr_arg (fun ψ : A →L[ℂ] ℂ => (ψ a).re) hcomb
    rw [add_apply, smul_apply, smul_apply] at heq
    simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at heq
    change t * (g a).re + s * (h a).re = (f a).re at heq
    have hha : 0 ≤ (h a).re := by
      have hh0 : 0 ≤ h a := by simpa [map_zero] using hh.1 ha
      exact (Complex.nonneg_iff.mp hh0).1
    nlinarith
  have hbound : ∀ x y : f.PreGNS,
      ‖(t : ℂ) * g (star (f.ofPreGNS x) * f.ofPreGNS y)‖ ≤ ‖x‖ * ‖y‖ := by
    intro x y
    let gp : A →ₚ[ℂ] ℂ := toPositiveLinearMap hg.1
    have hcs := norm_map_star_mul_sq_le_re gp (f.ofPreGNS x) (f.ofPreGNS y)
    have hx_le := hle_f (star (f.ofPreGNS x) * f.ofPreGNS x) (star_mul_self_nonneg _)
    have hy_le := hle_f (star (f.ofPreGNS y) * f.ofPreGNS y) (star_mul_self_nonneg _)
    have hgx_nn := map_star_mul_self_re_nonneg gp (f.ofPreGNS x)
    have hgy_nn := map_star_mul_self_re_nonneg gp (f.ofPreGNS y)
    have hnorm_sq : ∀ z : f.PreGNS, ‖z‖ ^ 2 = (f (star (f.ofPreGNS z) * f.ofPreGNS z)).re := by
      intro z
      have := congr_arg Complex.re (PositiveLinearMap.preGNS_norm_sq f z)
      norm_cast at this
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
      ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, hnorm_sq x, hnorm_sq y]
    calc t ^ 2 * ‖g (star (f.ofPreGNS x) * f.ofPreGNS y)‖ ^ 2
        ≤ t ^ 2 * ((gp (star (f.ofPreGNS x) * f.ofPreGNS x)).re *
            (gp (star (f.ofPreGNS y) * f.ofPreGNS y)).re) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg t)
      _ = (t * (g (star (f.ofPreGNS x) * f.ofPreGNS x)).re) *
          (t * (g (star (f.ofPreGNS y) * f.ofPreGNS y)).re) := by
          simp only [gp, toPositiveLinearMap_apply]; ring
      _ ≤ (f (star (f.ofPreGNS x) * f.ofPreGNS x)).re *
          (f (star (f.ofPreGNS y) * f.ofPreGNS y)).re :=
          mul_le_mul hx_le hy_le (mul_nonneg ht.le hgy_nn) (map_star_mul_self_re_nonneg f _)
  -- For each `y : f.PreGNS`, build the bounded linear functional `x ↦ t * g (star y * x)` on `f.GNS`.
  let formPre : f.PreGNS → (f.PreGNS →L[ℂ] ℂ) := fun y =>
    LinearMap.mkContinuous
      { toFun := fun x => (t : ℂ) * g (star (f.ofPreGNS y) * f.ofPreGNS x)
        map_add' := fun x₁ x₂ => by simp [mul_add, map_add, mul_add]
        map_smul' := fun c x => by simp [map_smul]; ring }
      ‖y‖ fun x => by
        simpa [mul_comm] using hbound y x
  let formGNS : f.PreGNS → (f.GNS →L[ℂ] ℂ) := fun y => (formPre y).fromCompletion
  let dualInv := (InnerProductSpace.toDual ℂ f.GNS).symm
  let S_pre : f.PreGNS →L[ℂ] f.GNS :=
    LinearMap.mkContinuous
      { toFun := fun y => dualInv (formGNS y)
        map_add' := fun y₁ y₂ => by
          have : formGNS (y₁ + y₂) = formGNS y₁ + formGNS y₂ := by
            ext z
            induction z using UniformSpace.Completion.induction_on with
            | hp => apply isClosed_eq <;> fun_prop
            | ih x =>
              rw [add_apply]
              simp only [formGNS, ContinuousLinearMap.fromCompletion_apply_coe]
              change (t : ℂ) * g (star (f.ofPreGNS y₁ + f.ofPreGNS y₂) * f.ofPreGNS x) =
                (t : ℂ) * g (star (f.ofPreGNS y₁) * f.ofPreGNS x) +
                (t : ℂ) * g (star (f.ofPreGNS y₂) * f.ofPreGNS x)
              simp [star_add, add_mul, map_add, mul_add]
          rw [this, map_add]
        map_smul' := fun c y => by
          have : formGNS (c • y) = starRingEnd ℂ c • formGNS y := by
            ext z
            induction z using UniformSpace.Completion.induction_on with
            | hp => apply isClosed_eq <;> fun_prop
            | ih x =>
              rw [smul_apply, smul_eq_mul]
              simp only [formGNS, ContinuousLinearMap.fromCompletion_apply_coe]
              change (t : ℂ) * g (star (c • f.ofPreGNS y) * f.ofPreGNS x) =
                starRingEnd ℂ c * ((t : ℂ) * g (star (f.ofPreGNS y) * f.ofPreGNS x))
              simp [star_smul, map_smul]; ring
          rw [this, map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply] }
      1 fun y => by
        rw [one_mul]
        change ‖dualInv (formGNS y)‖ ≤ ‖y‖
        rw [LinearIsometryEquiv.norm_map]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun z => ?_
        induction z using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_le (formGNS y).continuous.norm (continuous_const.mul continuous_norm)
        | ih x =>
          simp only [formGNS, ContinuousLinearMap.fromCompletion_apply_coe,
            UniformSpace.Completion.norm_coe]
          exact hbound y x
  let S : f.GNS →L[ℂ] f.GNS := S_pre.fromCompletion
  have hS_inner : ∀ x y : f.PreGNS,
      ⟪(y : f.GNS), S (x : f.GNS)⟫_ℂ = (t : ℂ) * g (star (f.ofPreGNS y) * f.ofPreGNS x) := by
    intro x y
    have h1 : ⟪S (x : f.GNS), (y : f.GNS)⟫_ℂ = formGNS x (y : f.GNS) := by
      show ⟪S_pre.fromCompletion (x : f.GNS), (y : f.GNS)⟫_ℂ = formGNS x (y : f.GNS)
      rw [ContinuousLinearMap.fromCompletion_apply_coe]
      exact InnerProductSpace.toDual_symm_apply
    have h2 : formGNS x (y : f.GNS) = (t : ℂ) * g (star (f.ofPreGNS x) * f.ofPreGNS y) :=
      ContinuousLinearMap.fromCompletion_apply_coe (formPre x) y
    have h3 : starRingEnd ℂ (g (star (f.ofPreGNS x) * f.ofPreGNS y)) =
        g (star (f.ofPreGNS y) * f.ofPreGNS x) := by
      have := map_star_eq_star_map (toPositiveLinearMap hg.1) (star (f.ofPreGNS x) * f.ofPreGNS y)
      simpa [star_mul, star_star, Complex.star_def] using this.symm
    rw [← inner_conj_symm, h1, h2, map_mul, Complex.conj_ofReal, h3]
  have hS_comm : S ∈ centralizer (π.range : Set (f.GNS →L[ℂ] f.GNS)) := by
    rintro _ ⟨a, rfl⟩
    ext z
    induction z using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq ((π a).continuous.comp S.continuous) (S.continuous.comp (π a).continuous)
    | ih x =>
      apply ext_inner_left ℂ
      intro w
      induction w using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      | ih y =>
        change ⟪(y : f.GNS), π a (S (x : f.GNS))⟫_ℂ = ⟪(y : f.GNS), S (π a (x : f.GNS))⟫_ℂ
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star]
        have hya : π (star a) (y : f.GNS) = ((f.toPreGNS (star a * f.ofPreGNS y) : f.PreGNS) : f.GNS) := by
          simp [π, PositiveLinearMap.gnsStarAlgHom_apply,
            PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe,
            PositiveLinearMap.leftMulMapPreGNS_apply]
        have hax : π a (x : f.GNS) = ((f.toPreGNS (a * f.ofPreGNS x) : f.PreGNS) : f.GNS) := by
          simp [π, PositiveLinearMap.gnsStarAlgHom_apply,
            PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe,
            PositiveLinearMap.leftMulMapPreGNS_apply]
        rw [hya, hax, hS_inner, hS_inner]
        simp [star_mul, mul_assoc]
  obtain ⟨α, hα⟩ := hirr S hS_comm
  have hfg_eq : ∀ a : A, (t : ℂ) * g a = α * f a := by
    intro a
    have := hS_inner (f.toPreGNS a) (f.toPreGNS 1)
    have hlhs : ⟪gnsCyclicVector f, S (π a (gnsCyclicVector f))⟫_ℂ = α * f a := by
      rw [hα, smul_apply, one_apply_eq_self, inner_smul_right, inner_gnsStarAlgHom_cyclicVector]
    rw [show ((f.toPreGNS 1 : f.PreGNS) : f.GNS) = gnsCyclicVector f from rfl,
      show ((f.toPreGNS a : f.PreGNS) : f.GNS) = π a (gnsCyclicVector f) from
        (gnsStarAlgHom_apply_cyclicVector f a).symm] at this
    simpa [star_one, one_mul] using this.symm.trans hlhs
  have hα_eq : α = (t : ℂ) := by
    have := hfg_eq 1
    rw [hg.2, mul_one, show f 1 = 1 from hφ.2, mul_one] at this
    exact this.symm
  ext a
  have := hfg_eq a
  rw [hα_eq] at this
  have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  exact mul_left_cancel₀ ht_ne this

/-- **Pure states and irreducibility of GNS** (Takesaki I.9.8 / Dixmier 2.5.4):
a state `φ ∈ stateSet A` is a pure state (extreme point of `stateSet A`) if and only if the
commutant of its GNS representation consists solely of scalar multiples of the identity. -/
theorem isPureState_iff_commutant_eq_scalars {φ : A →L[ℂ] ℂ} (hφ : φ ∈ stateSet A) :
    IsPureState φ ↔ HasScalarCommutant (toPositiveLinearMap hφ.1).gnsStarAlgHom :=
  ⟨isPureState_implies_scalarCommutant, scalarCommutant_implies_isPureState hφ⟩

end PureStates

end TruthMines.Core.OperatorTheory.OperatorAlgebras
