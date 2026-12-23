-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.SchwartzBruhat
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Absolute lattice sums and continuous periodization

Products of the existing scalar adelic height bounds control arbitrary vector tests.
The joint archimedean seminorm, not a separated Schwartz expansion, gives this decay.
-/

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure NumberField Set
open TruthMines.Core.NumberTheory.Arith
open scoped Classical ENNReal RestrictedProduct SchwartzMap Topology

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

noncomputable section

variable {I K : Type*} [Fintype I] [Field K] [NumberField K]

private def localWeight (v : Place K) (x : I → v.Completion) : ℝ :=
  ∏ i, (max 1 (v.moduleCharacter (x i))) ^ 3

private lemma localWeight_nonneg (v : Place K) (x : I → v.Completion) :
    0 ≤ localWeight v x :=
  Finset.prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans (le_max_left ..)) _

private lemma localWeight_continuous (v : Place K) :
    Continuous (localWeight (I := I) v) :=
  continuous_finsetProd _ fun i _ =>
    (continuous_const.max (v.continuous_moduleCharacter.comp (continuous_apply i))).pow _

private lemma localWeight_of_integer (w : FinPlace K) (x : FiniteVector I w)
    (hx : x ∈ integerVec I K (Place.fin w)) : localWeight (Place.fin w) x = 1 := by
  have hi (i : I) : ‖x i‖ ≤ 1 :=
    (Place.mem_subring_fin w _).mp ((AddSubgroup.mem_pi _).mp hx i (Set.mem_univ _))
  unfold localWeight
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Place.moduleCharacter_def, max_eq_left (pow_le_one₀ (norm_nonneg _) (hi i))]
  simp

private lemma finite_weight_bound (w : FinPlace K) (f : FiniteVector I w → ℂ)
    (hf : CompactLocallyConstant (Place.fin w) f) :
    ∃ C ≥ 0, ∀ x, localWeight (Place.fin w) x * ‖f x‖ ≤ C := by
  have hs : HasCompactSupport (fun x => localWeight (Place.fin w) x * ‖f x‖) :=
    hf.2.norm.mul_left
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous
    ((localWeight_continuous (I := I) (Place.fin w)).mul hf.1.continuous.norm)
  exact ⟨max 0 C, le_max_left .., fun x =>
    (le_abs_self _).trans ((hC x).trans (le_max_right ..))⟩

private lemma arch_weight_bound (f : 𝓢(ArchVector I K, ℂ)) :
    ∃ C ≥ 0, ∀ x, (∏ w : InfinitePlace K, localWeight (Place.inf w) (x w)) * ‖f x‖ ≤ C := by
  let N := ∑ w : InfinitePlace K, ∑ _ : I, (Place.inf w).deg * 3
  obtain ⟨C₀,h₀⟩ : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by simpa using! f.decay' 0 0
  obtain ⟨C₁,h₁⟩ : ∃ C : ℝ, ∀ x, ‖x‖ ^ N * ‖f x‖ ≤ C := by simpa using! f.decay' N 0
  refine ⟨max 0 (max C₀ C₁), le_max_left .., fun x => ?_⟩
  let M := max 1 ‖x‖
  have hw : (∏ w : InfinitePlace K, localWeight (Place.inf w) (x w)) ≤ M ^ N := by
    simp only [N, ← Finset.prod_pow_eq_pow_sum, localWeight]
    apply Finset.prod_le_prod₀
    · exact fun w _ => Finset.prod_nonneg fun i _ =>
        pow_nonneg (zero_le_one.trans (le_max_left ..)) _
    · intro w _
      apply Finset.prod_le_prod₀
      · exact fun i _ => pow_nonneg (zero_le_one.trans (le_max_left ..)) _
      intro i _
      have hi : ‖x w i‖ ≤ M := (norm_le_pi_norm (x w) i).trans
        ((norm_le_pi_norm x w).trans (le_max_right ..))
      rw [pow_mul, Place.moduleCharacter_def]
      exact pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..))
        (max_le (one_le_pow₀ (le_max_left ..)) (pow_le_pow_left₀ (norm_nonneg _) hi _)) _
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
  by_cases hx : ‖x‖ ≤ 1
  · change (max 1 ‖x‖)^N * ‖f x‖ ≤ _
    rw [max_eq_left hx, one_pow, one_mul]
    exact (h₀ x).trans ((le_max_left ..).trans (le_max_right ..))
  · change (max 1 ‖x‖)^N * ‖f x‖ ≤ _
    rw [max_eq_right (le_of_not_ge hx)]
    exact (h₁ x).trans ((le_max_right ..).trans (le_max_right ..))

private lemma swap_finprod {A : Type*} (f : I → A → ℝ)
    (hf : ∀ i, Function.HasFiniteMulSupport (f i)) :
    (∏ i, ∏ᶠ v, f i v) = ∏ᶠ v, ∏ i, f i v := by
  have h : ∀ᶠ v : A in cofinite, ∀ i, f i v = 1 := eventually_all.mpr hf
  obtain ⟨s, hs⟩ := Thesis.outside_finset h
  have hi (i : I) : (∏ᶠ v, f i v) = ∏ v ∈ s, f i v :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv =>
      by_contra fun hn => hv (hs _ hn i)
  have hj : (∏ᶠ v, ∏ i, f i v) = ∏ v ∈ s, ∏ i, f i v :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv =>
      by_contra fun hn => hv (Finset.prod_eq_one fun i _ => hs _ hn i)
  simp_rw [hi, hj]
  exact Finset.prod_comm

private def heightPow (x : I → Adele K) : ℝ := ∏ i, (x i).height ^ 3

private lemma joint_height (x : I → Adele K) :
    heightPow x = (∏ w : InfinitePlace K, localWeight (Place.inf w) (fun i => x i (Place.inf w))) *
      ∏ᶠ w : FinPlace K, localWeight (Place.fin w) (fun i => x i (Place.fin w)) := by
  let a (i : I) (v : Place K) := (max 1 (v.moduleCharacter (x i v))) ^ 3
  have ha (i : I) : ∀ᶠ v : Place K in cofinite, a i v = 1 :=
    (show ∀ᶠ v : Place K in cofinite, max 1 (v.moduleCharacter (x i v)) = 1 from
      Adele.finite_height (x i)).mono fun v h => by simp [a,h]
  have hb : ∀ᶠ v : Place K in cofinite, (∏ i, a i v) = 1 :=
    (eventually_all.mpr ha).mono fun v h => Finset.prod_eq_one fun i _ => h i
  have hx (i : I) : (x i).height ^ 3 = ∏ᶠ v, a i v := by
    rw [Adele.height, finprod_pow (Adele.finite_height (x i))]
  simp only [heightPow, hx]
  rw [swap_finprod a ha, Place.finprod_split hb]
  rfl

private def vectorDecay (x : I → Adele K) : ℝ := ∏ i, (x i).decay

private theorem RestrictedTest.decay (T : RestrictedTest I K) :
    ∃ C ≥ 0, ∀ x : I → Adele K, ‖T.eval x‖ ≤ C * vectorDecay x := by
  obtain ⟨D,hD,hArch⟩ := arch_weight_bound T.arch
  choose C hC hFin using fun w => finite_weight_bound w (T.fin w) (T.finite_test w)
  let B (w : FinPlace K) := if T.fin w = basicVec I w then 1 else C w
  have hB (w : FinPlace K) : 0 ≤ B w := by
    unfold B; split; exact zero_le_one; exact hC w
  have hBfin : Function.HasFiniteMulSupport B :=
    T.standard.mono fun w h => by simp [B,h]
  refine ⟨D * ∏ᶠ w, B w, mul_nonneg hD (finprod_nonneg hB), fun x => ?_⟩
  let z (w : FinPlace K) (i : I) := x i (Place.fin w)
  have zInt : ∀ᶠ w : FinPlace K in cofinite, z w ∈ integerVec I K (Place.fin w) :=
    Place.eventually_iff_fin.mp (toLocal I K x).2
  have hweight : Function.HasFiniteMulSupport (fun w => localWeight (Place.fin w) (z w)) :=
    zInt.mono fun w hw => localWeight_of_integer w (z w) hw
  have htest : Function.HasFiniteMulSupport (fun w => T.fin w (z w)) := by
    filter_upwards [zInt, T.standard] with w hz hw
    change T.fin w (z w) = 1
    rw [hw, basicVec, indicator_of_mem hz]
  have hnorm : Function.HasFiniteMulSupport (fun w => ‖T.fin w (z w)‖) :=
    (show ∀ᶠ w : FinPlace K in cofinite, T.fin w (z w) = 1 from htest).mono
      fun w h => by change ‖T.fin w (z w)‖ = 1; rw [h, norm_one]
  have hn : ‖∏ᶠ w, T.fin w (z w)‖ = ∏ᶠ w, ‖T.fin w (z w)‖ :=
    map_finprod (normHom : ℂ →*₀ ℝ) htest
  have hLocal (w : FinPlace K) : localWeight (Place.fin w) (z w) * ‖T.fin w (z w)‖ ≤ B w := by
    unfold B
    split
    · rename_i test
      rw [test, basicVec]
      by_cases h : z w ∈ integerVec I K (Place.fin w)
      · rw [indicator_of_mem h, localWeight_of_integer w _ h]
        simp
      · rw [indicator_of_notMem h]
        simp
    · exact hFin w _
  have hProd : heightPow x * ‖T.eval x‖ ≤ D * ∏ᶠ w, B w := by
    rw [joint_height]
    change (_ * ∏ᶠ w, localWeight (Place.fin w) (z w)) *
      ‖T.arch (fun w i => x i (Place.inf w)) * ∏ᶠ w, T.fin w (z w)‖ ≤ _
    rw [norm_mul, hn, mul_mul_mul_comm, ← finprod_mul_distrib hweight hnorm]
    exact mul_le_mul (hArch _) (finprod_le_finprod₀ (hweight.mul hnorm)
      (fun w => mul_nonneg (localWeight_nonneg _ _) (norm_nonneg _)) hBfin hLocal)
      (finprod_nonneg (fun w => mul_nonneg (localWeight_nonneg _ _) (norm_nonneg _))) hD
  have hp : 0 < heightPow x := Finset.prod_pos fun i _ => pow_pos (x i).height_pos _
  change ‖T.eval x‖ ≤ (D * ∏ᶠ w, B w) * ∏ i, ((x i).height ^ 3)⁻¹
  rw [Finset.prod_inv_distrib]
  simpa only [heightPow, div_eq_mul_inv] using
    (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hProd)

section LatticeSum

private lemma summable_prod_fin {A : Type*} (n : ℕ) (f : Fin n → A → ℝ)
    (h : ∀ i, Summable (f i)) (hn : ∀ i a, 0 ≤ f i a) :
    Summable fun x : Fin n → A => ∏ i, f i (x i) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    let E := (Fin.consEquiv (fun _ : Fin (n+1) => A)).symm
    let G (x : Fin n → A) := ∏ i, f i.succ (x i)
    let H (x : A × (Fin n → A)) := f 0 x.1 * G x.2
    have hg : Summable G := ih (fun i => f i.succ) (fun i => h i.succ) (fun i => hn i.succ)
    have hg₀ (x : Fin n → A) : 0 ≤ G x := Finset.prod_nonneg fun i _ => hn i.succ _
    have hF : Summable (fun a => ‖f 0 a‖) := by simpa [Real.norm_of_nonneg (hn 0 _)] using h 0
    have hG : Summable (fun x => ‖G x‖) := by simpa [Real.norm_of_nonneg (hg₀ _)] using hg
    have hH : Summable H := (hF.mul_norm hG).of_norm
    have he (x : Fin (n+1) → A) : (∏ i, f i (x i)) = H (E x) := by
      rw [Fin.prod_univ_succ]
      rfl
    have ht : Summable (H ∘ E) :=
      (Equiv.summable_iff (f := H) E).mpr hH
    exact (funext he).symm ▸ ht

private lemma summable_prod_vector {A : Type*} (f : I → A → ℝ)
    (h : ∀ i, Summable (f i)) (hn : ∀ i a, 0 ≤ f i a) :
    Summable fun x : I → A => ∏ i, f i (x i) := by
  let e := Fintype.equivFin I
  let E : (I → A) ≃ (Fin (Fintype.card I) → A) := Equiv.arrowCongr e (Equiv.refl A)
  let G (x : Fin (Fintype.card I) → A) := ∏ j, f (e.symm j) (x j)
  have hm (x : I → A) : (∏ i, f i (x i)) = (G ∘ E) x :=
    Fintype.prod_equiv e _ (fun j => f (e.symm j) (x (e.symm j))) (fun i => by simp)
  have hG : Summable G := summable_prod_fin _ (fun j => f (e.symm j))
    (fun j => h (e.symm j)) (fun j => hn (e.symm j))
  have ht : Summable (G ∘ E) := (Equiv.summable_iff (f := G) E).mpr hG
  exact (funext hm).symm ▸ ht

private theorem summable_vectorDecay :
    Summable (fun x : I → K => vectorDecay (diagVec I K x)) :=
  summable_prod_vector (fun _ a => Adele.decay (algebraMap K (Adele K) a))
    (fun _ => Adele.summable_decay K) (fun _ _ => Adele.decay_nonneg _)

private theorem schwartzBruhat_growth {f : (I → Adele K) → ℂ} (hf : f ∈ SchwartzBruhat I K) :
    Continuous f ∧ ∃ C ≥ 0, ∀ x : I → Adele K, ‖f x‖ ≤ C * vectorDecay x := by
  refine Submodule.span_induction
    (p := fun f _ => Continuous f ∧ ∃ C ≥ 0, ∀ x, ‖f x‖ ≤ C * vectorDecay x)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨T,rfl⟩
    exact ⟨T.continuous, T.decay⟩
  · exact ⟨continuous_const, 0, le_rfl, fun x => by simp⟩
  · rintro f g _ _ ⟨hf,C,hC,hbound⟩ ⟨hg,D,hD,hbound'⟩
    refine ⟨hf.add hg, C + D, add_nonneg hC hD, fun x => ?_⟩
    simpa only [Pi.add_apply, add_mul] using (norm_add_le (f x) (g x)).trans
      (add_le_add (hbound x) (hbound' x))
  · rintro c f _ ⟨hf,C,hC,hbound⟩
    refine ⟨continuous_const.smul hf, ‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun x => ?_⟩
    simpa only [Pi.smul_apply, norm_smul, mul_assoc] using
      (mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg c))

/-- Full Schwartz–Bruhat tests have absolute rational lattice sums and continuous periodizations. -/
theorem schwartzBruhat_summation {f : (I → Adele K) → ℂ} (hf : f ∈ SchwartzBruhat I K) :
    Continuous f ∧ Continuous (vecPeriod I K f) ∧
      Summable (fun x : I → K => ‖f (diagVec I K x)‖) := by
  obtain ⟨hc, C, hC, h⟩ := schwartzBruhat_growth hf
  refine ⟨hc, ?_, ((summable_vectorDecay (I := I) (K := K)).mul_left C).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun x => h (diagVec I K x))⟩
  obtain ⟨A,hA,hAineq⟩ := Adele.decay_add_bound K
  refine continuous_iff_continuousAt.2 fun y : I → Adele K => ?_
  choose M hM using fun i : I => exists_gt (Adele.height (y i))
  let U := {z : I → Adele K | ∀ i : I, (z i).height ≤ M i}
  let D := ∏ i : I, (A * M i)^3
  have hU : U ∈ 𝓝 y := by
    have hheight (i : I) : Continuous (fun z : I → Adele K => (z i).height) :=
      (Adele.continuous_height (K := K)).comp (continuous_apply i)
    exact eventually_all.mpr fun i => (hheight i).continuousAt.preimage_mem_nhds (ge_mem_nhds (hM i))
  have hu : Summable (fun x : I → K => (C * D) * vectorDecay (diagVec I K x)) :=
    summable_vectorDecay.mul_left (C * D)
  refine (continuousOn_tsum (s := U)
    (fun x : I → K => (hc.comp (continuous_const.add continuous_id)).continuousOn)
    hu ?_).continuousAt hU
  intro x z hz
  refine (h _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  unfold vectorDecay D
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · exact fun i _ => (Adele.decay_nonneg _)
  · intro i _
    have hM' := hz i
    refine (hAineq (diagVec I K x i) (z i)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hA (Adele.height_pos (z i)).le)
        (mul_le_mul_of_nonneg_left hM' hA) 3) (Adele.decay_nonneg _)

end LatticeSum

end

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

end
