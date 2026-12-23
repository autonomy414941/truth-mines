-- SPDX-License-Identifier: Apache-2.0
-- Adapted in part from Arith.Thesis.Measure and Arith.Thesis.Poisson
-- (openai/math commit 0a7d702b).
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.RestrictedProduct

/-! # The principal lattice in the finite-dimensional adelic additive group

Its quotient is compact, and the native dot-product characters separate points.
Fourier coefficients of periodization give the additive Poisson criterion.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Thesis
open scoped ENNReal Pointwise Topology

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

noncomputable section

variable (ι : Type*) [Fintype ι] (K : Type*) [Field K] [NumberField K]

def principalVec : AddSubgroup (ι → Adele K) :=
  AddSubgroup.pi Set.univ (fun _ => Adele.principal K)

private def principalCoords (x : principalVec ι K) : ι → Adele.principal K := fun i =>
  ⟨x.val i, (AddSubgroup.mem_pi Set.univ).mp x.property i (Set.mem_univ _)⟩

omit [Fintype ι] in
private theorem principalCoords_injective :
    Function.Injective (principalCoords ι K) := by
  intro x y h
  apply Subtype.ext
  funext i
  exact congrArg (fun p => (p i).val) h

omit [Fintype ι] in
private theorem principalCoords_continuous : Continuous (principalCoords ι K) := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

instance principalVec_discreteTopology : DiscreteTopology (principalVec ι K) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
  have he : ({x} : Set (principalVec ι K)) =
      (principalCoords ι K) ⁻¹' ({principalCoords ι K x} : Set (ι → Adele.principal K)) := by
    ext y
    simp [Set.preimage, (principalCoords_injective ι K).eq_iff]
  rw [he]
  exact (isOpen_discrete _).preimage (principalCoords_continuous ι K)

instance principalVec_countable : Countable (principalVec ι K) :=
  countable_of_Lindelof_of_discrete

omit [Fintype ι] in
theorem compact_reps_vec :
    ∃ S : Set (ι → Adele K), IsCompact S ∧
      ∀ x, ∃ g : principalVec ι K, g +ᵥ x ∈ S := by
  obtain ⟨S, hc, hs⟩ := Adele.compact_reps K
  refine ⟨Set.pi Set.univ (fun _ : ι => S), isCompact_univ_pi (fun _ => hc), ?_⟩
  intro x
  choose a ha using fun i : ι => hs (x i)
  let g : principalVec ι K :=
    ⟨fun i => -(algebraMap K (Adele K) (a i)), (AddSubgroup.mem_pi _).mpr fun i _ =>
      ⟨-(a i), map_neg _ _⟩⟩
  refine ⟨g, Set.mem_pi.mpr fun i _ => ?_⟩
  change -(algebraMap K (Adele K) (a i)) + x i ∈ S
  rw [add_comm, ← sub_eq_add_neg]
  exact ha i

omit [Fintype ι] in
theorem compact_quotient_vec : CompactSpace ((ι → Adele K) ⧸ principalVec ι K) := by
  obtain ⟨S, hc, hs⟩ := compact_reps_vec ι K
  let q := QuotientAddGroup.mk' (principalVec ι K)
  have he : q '' S = Set.univ := by
    apply eq_univ_of_forall
    rintro ⟨x⟩
    obtain ⟨g, hg⟩ := hs x
    refine ⟨g +ᵥ x, hg, ?_⟩
    change q (g.val + x) = q x
    have hq : q g.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr g.property
    rw [map_add, hq, zero_add]
  exact ⟨he ▸ hc.image (show Continuous q from QuotientAddGroup.continuous_mk)⟩

theorem exists_domain_vec :
    ∃ s, IsAddFundamentalDomain (principalVec ι K) s (dxVec ι K) ∧ dxVec ι K s ≠ ⊤ := by
  obtain ⟨S, hc, hS⟩ := compact_reps_vec ι K
  obtain ⟨s, hs, hm, hu⟩ := Thesis.tile_add (principalVec ι K) S hc.measurableSet hS
  have : IsAddHaarMeasure (dxVec ι K) := by
    unfold dxVec
    infer_instance
  exact ⟨s, .mk' hm.nullMeasurableSet hu, ((measure_mono hs).trans_lt hc.measure_lt_top).ne⟩


def diagVec (x : ι → K) : ι → Adele K := fun i => algebraMap K (Adele K) (x i)

omit [Fintype ι] in
theorem diagVec_add (x y : ι → K) :
    diagVec ι K (x+y) = diagVec ι K x + diagVec ι K y := by
  funext i
  exact map_add _ _ _

def principalEquivVec : (ι → K) ≃ principalVec ι K :=
  Equiv.ofBijective (fun x =>
    ⟨diagVec ι K x, (AddSubgroup.mem_pi _).mpr fun i _ => ⟨x i, rfl⟩⟩) <| by
      constructor
      · intro x y h
        funext i
        exact (algebraMap K (Adele K)).injective (congrArg (fun a => a.val i) h)
      · intro X
        let Y : ι → K := fun i => (Adele.principalEquiv K).symm (principalCoords ι K X i)
        refine ⟨Y, Subtype.ext ?_⟩
        funext i
        exact congrArg Subtype.val ((Adele.principalEquiv K).apply_symm_apply
          (principalCoords ι K X i))

def vecChar (Y : ι → K) : AddChar (ι → Adele K) ℂ where
  toFun x := Adele.psi (∑ i, algebraMap K (Adele K) (Y i) * x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

theorem continuous_vecChar (Y : ι → K) : Continuous (vecChar ι K Y) :=
  Adele.continuous_psi.comp (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_apply i))

theorem vecChar_zero (X : ι → Adele K) : vecChar ι K 0 X = 1 := by
  simp [vecChar]

theorem vecChar_add (Y Z : ι → K) (X : ι → Adele K) :
    vecChar ι K (Y+Z) X = vecChar ι K Y X * vecChar ι K Z X := by
  simp only [vecChar, AddChar.coe_mk, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib,
    AddChar.map_add_eq_mul]

theorem norm_vecChar (Y : ι → K) (X : ι → Adele K) : ‖vecChar ι K Y X‖ = 1 :=
  Adele.norm_psi _

theorem vecChar_principal (Y : ι → K) (X : principalVec ι K) : vecChar ι K Y X.val = 1 := by
  obtain ⟨X, rfl⟩ := (principalEquivVec ι K).surjective X
  change Adele.psi (∑ i, algebraMap K (Adele K) (Y i) * algebraMap K (Adele K) (X i)) = 1
  simp_rw [← map_mul]
  rw [← _root_.map_sum]
  exact Adele.psi_diag _

private theorem vecChar_single_left [DecidableEq ι] (i : ι) (a : K) (X : ι → Adele K) :
    vecChar ι K (Pi.single i a : ι → K) X = Adele.psi (algebraMap K (Adele K) a * X i) := by
  let r : ι → K := Pi.single i a
  have hr : (∑ j, algebraMap K (Adele K) (r j) * X j) =
      algebraMap K (Adele K) a * X i := by
    rw [Finset.sum_eq_single i]
    · simp [r]
    · intro j _ hj
      simp [r, Pi.single_eq_of_ne hj]
    · simp
  exact congrArg (fun y => Adele.psi y) hr

private theorem vecChar_single_right [DecidableEq ι] (i : ι) (Y : ι → K) (x : Adele K) :
    vecChar ι K Y (Pi.single i x : ι → Adele K) = Adele.psi (algebraMap K (Adele K) (Y i) * x) := by
  let u : ι → Adele K := Pi.single i x
  have hu : (∑ j, algebraMap K (Adele K) (Y j) * u j) =
      algebraMap K (Adele K) (Y i) * x := by
    rw [Finset.sum_eq_single i]
    · simp [u]
    · intro j _ hj
      simp [u, Pi.single_eq_of_ne hj]
    · simp
  exact congrArg (fun y => Adele.psi y) hu

theorem vecChar_separates (X : ι → Adele K) (h : ∀ Y, vecChar ι K Y X = 1) :
    X ∈ principalVec ι K := by
  classical
  refine (AddSubgroup.mem_pi _).mpr fun i _ => ?_
  apply Adele.psi_separates
  intro a
  rw [mul_comm, ← vecChar_single_left]
  exact h _

theorem vecChar_nondegenerate (Y : ι → K) (hY : Y ≠ 0) :
    ∃ X, vecChar ι K Y X ≠ 1 := by
  classical
  have hi : ∃ i, Y i ≠ 0 := by
    by_contra! h
    exact hY (funext h)
  obtain ⟨i, hi⟩ := hi
  obtain ⟨x, hx⟩ := psi_nondegenerate (Y i) hi
  exact ⟨(Pi.single i x : ι → Adele K), by rwa [vecChar_single_right]⟩


def vecTraceSum (F : (ι → Adele K) → ℂ) : ℂ :=
  ∑' X : ι → K, F (diagVec ι K X)

def vecPeriod (F : (ι → Adele K) → ℂ) (Y : ι → Adele K) : ℂ :=
  ∑' X : ι → K, F (diagVec ι K X + Y)

/-- Fourier transform with the actual product of the arithmetic additive
Haar measures and the standard additive character of the adeles. -/
def vecFourier (F : (ι → Adele K) → ℂ) (Y : ι → Adele K) : ℂ :=
  ∫ X, F X * Adele.psi (-(∑ i, Y i * X i)) ∂dxVec ι K

/-- Fourier coefficients of the actual periodization on the compact
adelic vector quotient. Integrability, continuous periodization and
summability of the Fourier coefficients are the analytic conditions
proved for Schwartz–Bruhat tests in `Growth.lean` and `Poisson.lean`. -/
theorem vecTraceSum_hat {s : Set (ι → Adele K)}
    (hs : IsAddFundamentalDomain (principalVec ι K) s (dxVec ι K))
    (hvol : dxVec ι K s ≠ ⊤) {F : (ι → Adele K) → ℂ}
    (hF : Integrable F (dxVec ι K)) (hFc : Continuous F)
    (hP : Continuous (vecPeriod ι K F))
    (hSum : Summable fun Y : ι → K => vecFourier ι K F (diagVec ι K Y)) :
    vecTraceSum ι K (vecFourier ι K F) =
      ((dxVec ι K).real s : ℂ) * vecTraceSum ι K F := by
  let χ := vecChar ι K
  let P := vecPeriod ι K F
  have hP0 : P 0 = vecTraceSum ι K F := by simp [P, vecPeriod, vecTraceSum]
  rw [← hP0]
  have : CompactSpace ((ι → Adele K) ⧸ principalVec ι K) := compact_quotient_vec ι K
  let : IsAddHaarMeasure (dxVec ι K) := by unfold dxVec; infer_instance
  unfold vecTraceSum
  refine quotient_series hs hvol χ (continuous_vecChar ι K) (vecChar_zero ι K)
    (vecChar_add ι K) (norm_vecChar ι K) (vecChar_principal ι K) (vecChar_separates ι K)
    (vecChar_nondegenerate ι K) P hP ?_ _ hSum ?_
  · intro g y
    obtain ⟨x, rfl⟩ := (principalEquivVec ι K).surjective g
    change (∑' z : ι → K, F (diagVec ι K z + (diagVec ι K x + y))) =
      ∑' z : ι → K, F (diagVec ι K z + y)
    simp_rw [← add_assoc, ← diagVec_add]
    exact (Equiv.addRight x).tsum_eq (fun z => F (diagVec ι K z + y))
  intro Y
  let g (X : ι → Adele K) := F X * χ (-Y) X
  have hg : Integrable g (dxVec ι K) := by
    refine hF.mono (hFc.mul (continuous_vecChar ι K (-Y))).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun X => by simp [g, χ, norm_vecChar]
  have hChar (X : ι → Adele K) :
      χ (-Y) X = Adele.psi (-(∑ i, diagVec ι K Y i * X i)) := by
    change Adele.psi (∑ i, algebraMap K (Adele K) ((-Y) i) * X i) = _
    simp only [Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, diagVec]
  have eF : (fun y => P y * χ (-Y) y) =
      fun y => ∑' x : ι → K, g (principalEquivVec ι K x +ᵥ y) := by
    funext y
    change (∑' x : ι → K, F (diagVec ι K x + y)) * χ (-Y) y =
      ∑' x : ι → K, g (principalEquivVec ι K x +ᵥ y)
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    change F (diagVec ι K x + y) * χ (-Y) y =
      F (diagVec ι K x + y) *
        χ (-Y) ((principalEquivVec ι K x).val + y)
    rw [AddChar.map_add_eq_mul, vecChar_principal, one_mul]
  have eu := (unfold_periodize_add (μ := dxVec ι K) hs (principalEquivVec ι K) hg).2.1
  rw [eF, eu]
  unfold vecFourier
  exact integral_congr_ae (Filter.Eventually.of_forall fun X =>
    congrArg (fun z => F X * z) (hChar X))


/-- The genuine Fourier inversion law for a given analytic class implies
Poisson on the finite-dimensional adelic vector space. No hypothesis
identifies the sums in advance. -/
theorem vecPoisson_of_fourier_inversion {F : (ι → Adele K) → ℂ}
    (hF : Integrable F (dxVec ι K)) (hFc : Continuous F)
    (hG : Integrable (vecFourier ι K F) (dxVec ι K)) (hGc : Continuous (vecFourier ι K F))
    (hP : Continuous (vecPeriod ι K F)) (hQ : Continuous (vecPeriod ι K (vecFourier ι K F)))
    (hSumF : Summable fun X : ι → K => F (diagVec ι K X))
    (hSumG : Summable fun Y : ι → K => vecFourier ι K F (diagVec ι K Y))
    (hInv : ∀ Y : ι → K,
        vecFourier ι K (vecFourier ι K F) (diagVec ι K Y) = F (diagVec ι K (-Y))) :
    vecTraceSum ι K F = vecTraceSum ι K (vecFourier ι K F) := by
  obtain ⟨s, hs, hv⟩ := exists_domain_vec ι K
  have hh : Summable fun Y : ι → K =>
      vecFourier ι K (vecFourier ι K F) (diagVec ι K Y) := by
    simp only [hInv]
    exact (Equiv.neg (ι → K)).summable_iff.mpr hSumF
  have h₁ := vecTraceSum_hat ι K hs hv hF hFc hP hSumG
  have h₂ := vecTraceSum_hat ι K hs hv hG hGc hQ hh
  have hTrace : vecTraceSum ι K (vecFourier ι K (vecFourier ι K F)) = vecTraceSum ι K F := by
    unfold vecTraceSum
    simp only [hInv]
    exact (Equiv.neg (ι → K)).tsum_eq (fun X => F (diagVec ι K X))
  rw [hTrace] at h₂
  have hpositive : 1 + ((dxVec ι K).real s : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + (dxVec ι K).real s ≠ 0 by positivity)
  apply mul_left_cancel₀ hpositive
  rw [add_mul, add_mul, one_mul, one_mul, ← h₂, ← h₁, add_comm]



end

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

end
