/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Poisson

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure NumberField Set Filter
open scoped Classical ENNReal Pointwise BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Adele
open TruthMines.Core.NumberTheory.Automorphic
namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

variable {J K : Type*} [Fintype J] [Field K] [NumberField K]

def normalizedVectorDomain (J : Type*) (K : Type*) [Field K] [NumberField K] :
    Set (J → Adele K) :=
  Set.pi Set.univ fun _ : J => (exists_compact_exact_adele_domain K).choose

theorem normalizedVectorDomain_measurable :
    MeasurableSet (normalizedVectorDomain J K) := by
  exact MeasurableSet.pi Set.countable_univ fun _ _ =>
    (exists_compact_exact_adele_domain K).choose_spec.1

omit [Fintype J] in
theorem normalizedVectorDomain_subset_compact :
    ∃ S : Set (J → Adele K), IsCompact S ∧ normalizedVectorDomain J K ⊆ S := by
  obtain ⟨S,hS,hs⟩ := (exists_compact_exact_adele_domain K).choose_spec.2.1
  exact ⟨Set.pi Set.univ fun _ : J => S, isCompact_univ_pi fun _ => hS,
    fun x hx i hi => hs (hx i hi)⟩

theorem normalizedVectorDomain_fundamental :
    IsAddFundamentalDomain (principalVec J K) (normalizedVectorDomain J K) (dxVec J K) := by
  have hu := (exists_compact_exact_adele_domain K).choose_spec.2.2
  refine .mk' normalizedVectorDomain_measurable.nullMeasurableSet fun x => ?_
  choose y hy huniq using fun j : J => hu (x j)
  refine ⟨⟨fun j => (y j).val, (AddSubgroup.mem_pi _).mpr fun j _ => (y j).property⟩, ?_, ?_⟩
  · exact fun j _ => hy j
  · intro z hz
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (huniq j ⟨z.val j, (AddSubgroup.mem_pi _).mp z.property j
      (Set.mem_univ _)⟩ (hz j (Set.mem_univ j)))

theorem normalizedVectorDomain_measure : dxVec J K (normalizedVectorDomain J K) = 1 := by
  have h := (exists_compact_exact_adele_domain K).choose_spec
  have hs : IsAddFundamentalDomain (principal K) (exists_compact_exact_adele_domain K).choose
      (Adele.dx K) := .mk' h.1.nullMeasurableSet h.2.2
  rw [normalizedVectorDomain, dxVec, Measure.pi_pi]
  have hvol : Adele.dx K (exists_compact_exact_adele_domain K).choose = 1 :=
    adele_dx_domain_eq_one hs
  rw [Finset.prod_const, hvol]
  simp

theorem vecFourier_translate_diag {f : (J → Adele K) → ℂ}
    (t : J → Adele K) (Y : J → K) :
    vecFourier J K (fun X => f (X+t)) (diagVec J K Y) =
      vecFourier J K f (diagVec J K Y) * vecChar J K Y t := by
  let : IsAddHaarMeasure (dxVec J K) := by unfold dxVec; infer_instance
  let c := vecChar J K Y t
  let g (X : J → Adele K) := f X * Adele.psi (-(∑ i, diagVec J K Y i * X i))
  have h : ∀ X : J → Adele K,
      f (X+t) * Adele.psi (-(∑ i, diagVec J K Y i * X i)) = g (X+t) * c := by
    intro X
    dsimp [g,c]
    have hsum : (∑ i, diagVec J K Y i * (X i+t i)) =
      (∑ i, diagVec J K Y i * X i) + ∑ i, diagVec J K Y i * t i := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsum, neg_add, AddChar.map_add_eq_mul, mul_assoc, mul_assoc]
    congr 1
    change Adele.psi (-(∑ i, diagVec J K Y i * X i)) =
      Adele.psi (-(∑ i, diagVec J K Y i * X i)) *
        (Adele.psi (-(∑ i, diagVec J K Y i * t i)) *
          Adele.psi (∑ i, diagVec J K Y i * t i))
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, mul_one]
  unfold vecFourier
  simp_rw [h]
  rw [integral_mul_const, integral_add_right_eq_self]

theorem vecPeriod_fourier_series {f : (J → Adele K) → ℂ}
    (hf : f ∈ SchwartzBruhat J K) (t : J → Adele K) :
    vecPeriod J K f t =
      ∑' Y : J → K, vecFourier J K f (diagVec J K Y) * vecChar J K Y t := by
  let : IsAddHaarMeasure (dxVec J K) := by unfold dxVec; infer_instance
  obtain ⟨hfc,hP,hSum⟩ := schwartzBruhat_summation hf
  obtain ⟨_,_,hSumhat⟩ := schwartzBruhat_summation (vecFourier_mem hf)
  let g : (J → Adele K) → ℂ := fun X => f (X+t)
  have hgi : Integrable g (dxVec J K) := (schwartzBruhat_integrable hf).comp_add_right t
  have hgc : Continuous g := hfc.comp (continuous_id.add continuous_const)
  have hPg : Continuous (vecPeriod J K g) := by
    have he : vecPeriod J K g = fun X => vecPeriod J K f (X+t) := by
      funext X
      simp [vecPeriod,g,add_assoc]
    rw [he]
    exact hP.comp (continuous_id.add continuous_const)
  have hsumg : Summable (fun Y : J → K => vecFourier J K g (diagVec J K Y)) := by
    apply Summable.of_norm
    simpa only [g, vecFourier_translate_diag, norm_mul, norm_vecChar, mul_one] using hSumhat
  have hz := vecTraceSum_hat J K normalizedVectorDomain_fundamental
    (normalizedVectorDomain_measure (J:=J) (K:=K) ▸ ENNReal.one_ne_top)
    hgi hgc hPg hsumg
  rw [show (dxVec J K).real (normalizedVectorDomain J K) = 1 by
    simp [Measure.real, normalizedVectorDomain_measure], Complex.ofReal_one, one_mul] at hz
  simpa only [vecTraceSum, g, vecPeriod, vecFourier_translate_diag] using hz.symm


/-- Extension by zero along a set of actual coordinates. -/
def extendVector (p : J → Prop) [DecidablePred p] (x : Subtype p → Adele K) : J → Adele K :=
  fun j => if h : p j then x ⟨j,h⟩ else 0

omit [Fintype J] in
theorem continuous_extendVector (p : J → Prop) [DecidablePred p] :
    Continuous (extendVector (K:=K) p) := by
  apply continuous_pi
  intro j
  by_cases hj : p j
  · simpa [extendVector,hj] using (continuous_apply (⟨j,hj⟩ : Subtype p) : Continuous
      (fun x : Subtype p → Adele K => x ⟨j,hj⟩))
  · simpa [extendVector,hj] using (continuous_const : Continuous
      (fun _ : Subtype p → Adele K => (0 : Adele K)))

theorem vecChar_extendVector (p : J → Prop) [DecidablePred p] (Y : J → K)
    (x : Subtype p → Adele K) :
    vecChar J K Y (extendVector p x) = vecChar (Subtype p) K (fun j => Y j) x := by
  change Adele.psi (∑ j, algebraMap K (Adele K) (Y j) * extendVector p x j) =
    Adele.psi (∑ j : Subtype p, algebraMap K (Adele K) (Y j.val) * x j)
  congr 1
  calc
    _ = ∑ j ∈ Finset.univ.filter p, algebraMap K (Adele K) (Y j) * extendVector p x j := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      have hnj : ¬ p j := by simpa using hj
      simp [extendVector,hnj]
    _ = _ := by
      rw [Finset.sum_subtype (p := p) (Finset.univ.filter p) (by simp)]
      apply Finset.sum_congr rfl
      intro j _
      simp [extendVector,j.property]

theorem integral_vecChar_normalizedVectorDomain (Y : J → K) :
    (∫ x in normalizedVectorDomain J K, vecChar J K Y x ∂dxVec J K) =
      if Y=0 then 1 else 0 := by
  by_cases hY : Y=0
  · subst Y
    rw [ite_eq_left rfl]
    simp only [vecChar_zero, integral_const, Measure.real,
      Measure.restrict_apply_univ, normalizedVectorDomain_measure, ENNReal.toReal_one,
      one_smul]
  · rw [ite_eq_right hY]
    obtain ⟨t,ht⟩ := vecChar_nondegenerate J K Y hY
    let : IsAddHaarMeasure (dxVec J K) := by unfold dxVec; infer_instance
    have hshift := (Thesis.shift_add normalizedVectorDomain_fundamental
      (vecChar J K Y) (fun g x => by
        change vecChar J K Y (g.val+x) = _
        rw [AddChar.map_add_eq_mul,vecChar_principal,one_mul]) t).2
    simp_rw [AddChar.map_add_eq_mul,integral_const_mul] at hshift
    by_contra h
    exact ht (mul_right_cancel₀ h (hshift.trans (one_mul _).symm))

/-- Averaging the actual adelic additive periodization over a block of the
principal torus retains exactly the rational dual vectors annihilating it. -/
theorem vecPeriod_coordinate_average {f : (J → Adele K) → ℂ} (hf : f ∈ SchwartzBruhat J K)
    (p : J → Prop) [DecidablePred p] :
    (∫ x in normalizedVectorDomain (Subtype p) K,
      vecPeriod J K f (extendVector p x) ∂dxVec (Subtype p) K) =
      ∑' Y : J → K, if ∀ j : Subtype p, Y j.val = 0
        then vecFourier J K f (diagVec J K Y) else 0 := by
  let H := Subtype p
  let ν := (dxVec H K).restrict (normalizedVectorDomain H K)
  let c : (J → K) → ℂ := fun Y => vecFourier J K f (diagVec J K Y)
  let a : (J → K) → (H → Adele K) → ℂ :=
    fun Y x => c Y * vecChar H K (fun j => Y j.val) x
  have hν : ν univ = 1 := by
    change ((dxVec H K).restrict (normalizedVectorDomain H K)) univ = 1
    rw [Measure.restrict_apply_univ, normalizedVectorDomain_measure]
  let : Countable (J → K) := (principalEquivVec J K).injective.countable
  obtain ⟨_,_,hc⟩ := schwartzBruhat_summation (vecFourier_mem hf)
  have ha_cont (Y : J → K) : Continuous (a Y) :=
    continuous_const.mul (continuous_vecChar H K _)
  have hnorm (Y : J → K) (x : H → Adele K) : ‖a Y x‖ₑ = ENNReal.ofReal ‖c Y‖ := by
    rw [← ofReal_norm]
    simp [a,norm_vecChar]
  have hfin : ∑' Y, ∫⁻ x, ‖a Y x‖ₑ ∂ν ≠ ⊤ := by
    simp_rw [hnorm,lintegral_const,hν,mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hc]
    exact ENNReal.ofReal_ne_top
  change (∫ x, vecPeriod J K f (extendVector p x) ∂ν) = _
  simp_rw [vecPeriod_fourier_series hf, vecChar_extendVector]
  change (∫ x, ∑' Y, a Y x ∂ν) = _
  rw [integral_tsum (fun Y => (ha_cont Y).aestronglyMeasurable) hfin]
  apply tsum_congr
  intro Y
  change (∫ x, c Y * vecChar H K (fun j => Y j.val) x ∂ν) = _
  rw [integral_const_mul, integral_vecChar_normalizedVectorDomain]
  by_cases hY : ∀ j : H, Y j.val = 0
  · have hzero : (fun j : H => Y j.val) = 0 := funext hY
    rw [ite_eq_left hzero, ite_eq_left hY, mul_one]
  · have hnz : (fun j : H => Y j.val) ≠ 0 := fun hh => hY (congrFun hh)
    rw [ite_eq_right hnz, ite_eq_right hY, mul_zero]

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
end
end
