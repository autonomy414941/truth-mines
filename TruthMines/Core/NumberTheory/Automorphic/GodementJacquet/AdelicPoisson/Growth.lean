-- SPDX-License-Identifier: Apache-2.0
-- Adapted in part from Arith.Thesis.Growth (openai/math commit 0a7d702b).
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.SchwartzBruhat
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Summable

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

private def localWeight (k : ℕ) (v : Place K) (x : I → v.Completion) : ℝ :=
  ∏ i, (max 1 (v.moduleCharacter (x i))) ^ k

private lemma localWeight_nonneg (k : ℕ) (v : Place K) (x : I → v.Completion) :
    0 ≤ localWeight k v x :=
  Finset.prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans (le_max_left ..)) _

private lemma localWeight_continuous (k : ℕ) (v : Place K) :
    Continuous (localWeight k (I := I) v) :=
  continuous_finsetProd _ fun i _ =>
    (continuous_const.max (v.continuous_moduleCharacter.comp (continuous_apply i))).pow _

private lemma localWeight_of_integer (k : ℕ) (w : FinPlace K) (x : FiniteVector I w)
    (hx : x ∈ integerVec I K (Place.fin w)) : localWeight k (Place.fin w) x = 1 := by
  have hi (i : I) : ‖x i‖ ≤ 1 :=
    (Place.mem_subring_fin w _).mp ((AddSubgroup.mem_pi _).mp hx i (Set.mem_univ _))
  unfold localWeight
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Place.moduleCharacter_def, max_eq_left (pow_le_one₀ (norm_nonneg _) (hi i))]
  simp

private lemma finite_weight_bound (k : ℕ) (w : FinPlace K) (f : FiniteVector I w → ℂ)
    (hf : CompactLocallyConstant (Place.fin w) f) :
    ∃ C ≥ 0, ∀ x, localWeight k (Place.fin w) x * ‖f x‖ ≤ C := by
  have hs : HasCompactSupport (fun x => localWeight k (Place.fin w) x * ‖f x‖) :=
    hf.2.norm.mul_left
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous
    ((localWeight_continuous k (I := I) (Place.fin w)).mul hf.1.continuous.norm)
  exact ⟨max 0 C, le_max_left .., fun x =>
    (le_abs_self _).trans ((hC x).trans (le_max_right ..))⟩

private def archWeightDegree (k : ℕ) : ℕ :=
  ∑ w : InfinitePlace K, ∑ _ : I, (Place.inf w).deg * k

private lemma arch_weight_le (k : ℕ) (f : 𝓢(ArchVector I K, ℂ)) (C₀ C₁ : ℝ)
    (h₀ : ∀ x, ‖f x‖ ≤ C₀)
    (h₁ : ∀ x, ‖x‖ ^ archWeightDegree (I:=I) (K:=K) k * ‖f x‖ ≤ C₁)
    (x : ArchVector I K) :
    (∏ w : InfinitePlace K, localWeight k (Place.inf w) (x w)) * ‖f x‖ ≤
      max 0 (max C₀ C₁) := by
  let N := archWeightDegree (I:=I) (K:=K) k
  let M := max 1 ‖x‖
  have hw : (∏ w : InfinitePlace K, localWeight k (Place.inf w) (x w)) ≤ M ^ N := by
    simp only [N, archWeightDegree, ← Finset.prod_pow_eq_pow_sum, localWeight]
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

private lemma arch_weight_bound (k : ℕ) (f : 𝓢(ArchVector I K, ℂ)) :
    ∃ C ≥ 0, ∀ x, (∏ w : InfinitePlace K, localWeight k (Place.inf w) (x w)) * ‖f x‖ ≤ C := by
  let N := archWeightDegree (I:=I) (K:=K) k
  obtain ⟨C₀,h₀⟩ : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by simpa using! f.decay' 0 0
  obtain ⟨C₁,h₁⟩ : ∃ C : ℝ, ∀ x, ‖x‖ ^ N * ‖f x‖ ≤ C := by simpa using! f.decay' N 0
  exact ⟨max 0 (max C₀ C₁),le_max_left ..,arch_weight_le k f C₀ C₁ h₀ h₁⟩

private theorem arch_weight_bound_uniform (k : ℕ) (A : Set 𝓢(ArchVector I K,ℂ))
    (hA : Bornology.IsVonNBounded ℝ A) :
    ∃ C≥0, ∀ f∈A,∀ x,(∏ w : InfinitePlace K,localWeight k (Place.inf w) (x w))*‖f x‖≤C := by
  let N := archWeightDegree (I:=I) (K:=K) k
  have h := ((schwartz_withSeminorms ℝ (ArchVector I K) ℂ).isVonNBounded_iff_seminorm_bounded).1 hA
  obtain ⟨C₀,hC₀,h₀⟩ := h (0,0)
  obtain ⟨C₁,hC₁,h₁⟩ := h (N,0)
  refine ⟨max 0 (max C₀ C₁),le_max_left ..,?_⟩
  intro f hf
  apply arch_weight_le k f C₀ C₁
  · intro x
    have hb := SchwartzMap.le_seminorm ℝ 0 0 f x
    simpa using hb.trans (h₀ f hf).le
  · intro x
    have hb := SchwartzMap.le_seminorm ℝ N 0 f x
    simpa using hb.trans (h₁ f hf).le

private def heightPow (k : ℕ) (x : I → Adele K) : ℝ := ∏ i, (x i).height ^ k

private lemma joint_height (k : ℕ) (x : I → Adele K) :
    heightPow k x = (∏ w : InfinitePlace K, localWeight k (Place.inf w) (fun i => x i (Place.inf w))) *
      ∏ᶠ w : FinPlace K, localWeight k (Place.fin w) (fun i => x i (Place.fin w)) := by
  let a (i : I) (v : Place K) := (max 1 (v.moduleCharacter (x i v))) ^ k
  have ha (i : I) : ∀ᶠ v : Place K in cofinite, a i v = 1 :=
    (show ∀ᶠ v : Place K in cofinite, max 1 (v.moduleCharacter (x i v)) = 1 from
      Adele.finite_height (x i)).mono fun v h => by simp [a,h]
  have hb : ∀ᶠ v : Place K in cofinite, (∏ i, a i v) = 1 :=
    (eventually_all.mpr ha).mono fun v h => Finset.prod_eq_one fun i _ => h i
  have hx (i : I) : (x i).height ^ k = ∏ᶠ v, a i v := by
    rw [Adele.height, finprod_pow (Adele.finite_height (x i))]
  simp only [heightPow, hx]
  rw [prod_finprod_comm Finset.univ a (fun i _ => ha i), Place.finprod_split hb]
  rfl

def vectorDecayPow (k : ℕ) (x : I → Adele K) : ℝ := ∏ i, ((x i).height ^ k)⁻¹

private theorem RestrictedTest.decay_of_bounds (T : RestrictedTest I K) (k : ℕ)
    (D : ℝ) (hD : 0≤D) (B : FinPlace K→ℝ) (hB : ∀ w,0≤B w)
    (hBfin : Function.HasFiniteMulSupport B)
    (hArch : ∀ x,(∏ w : InfinitePlace K, localWeight k (Place.inf w) (x w))*‖T.arch x‖≤D)
    (hLocal : ∀ w z,localWeight k (Place.fin w) z*‖T.fin w z‖≤B w)
    (x : I→Adele K) : ‖T.eval x‖≤(D*∏ᶠ w,B w)*vectorDecayPow k x := by
  let z (w : FinPlace K) (i : I) := x i (Place.fin w)
  have zInt : ∀ᶠ w : FinPlace K in cofinite, z w ∈ integerVec I K (Place.fin w) :=
    Place.eventually_iff_fin.mp (toLocal I K x).2
  have hweight : Function.HasFiniteMulSupport (fun w => localWeight k (Place.fin w) (z w)) :=
    zInt.mono fun w hw => localWeight_of_integer k w (z w) hw
  have htest : Function.HasFiniteMulSupport (fun w => T.fin w (z w)) := by
    filter_upwards [zInt, T.standard] with w hz hw
    change T.fin w (z w) = 1
    rw [hw, basicVec, indicator_of_mem hz]
  have hnorm : Function.HasFiniteMulSupport (fun w => ‖T.fin w (z w)‖) :=
    (show ∀ᶠ w : FinPlace K in cofinite, T.fin w (z w) = 1 from htest).mono
      fun w h => by change ‖T.fin w (z w)‖ = 1; rw [h, norm_one]
  have hn : ‖∏ᶠ w, T.fin w (z w)‖ = ∏ᶠ w, ‖T.fin w (z w)‖ :=
    map_finprod (normHom : ℂ →*₀ ℝ) htest
  have hProd : heightPow k x * ‖T.eval x‖ ≤ D * ∏ᶠ w, B w := by
    rw [joint_height k]
    change (_ * ∏ᶠ w, localWeight k (Place.fin w) (z w)) *
      ‖T.arch (fun w i => x i (Place.inf w)) * ∏ᶠ w, T.fin w (z w)‖ ≤ _
    rw [norm_mul, hn, mul_mul_mul_comm, ← finprod_mul_distrib hweight hnorm]
    exact mul_le_mul (hArch _) (finprod_le_finprod₀ (hweight.mul hnorm)
      (fun w => mul_nonneg (localWeight_nonneg k _ _) (norm_nonneg _)) hBfin (fun w=>hLocal w (z w)))
      (finprod_nonneg (fun w => mul_nonneg (localWeight_nonneg k _ _) (norm_nonneg _))) hD
  have hp : 0 < heightPow k x := Finset.prod_pos fun i _ => pow_pos (x i).height_pos _
  change ‖T.eval x‖ ≤ (D * ∏ᶠ w, B w) * ∏ i, ((x i).height ^ k)⁻¹
  rw [Finset.prod_inv_distrib]
  simpa only [heightPow, div_eq_mul_inv] using
    (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hProd)

private theorem RestrictedTest.decay (T : RestrictedTest I K) (k : ℕ) :
    ∃ C ≥ 0, ∀ x : I → Adele K, ‖T.eval x‖ ≤ C * vectorDecayPow k x := by
  obtain ⟨D,hD,hArch⟩ := arch_weight_bound k T.arch
  choose C hC hFin using fun w => finite_weight_bound k w (T.fin w) (T.finite_test w)
  let B (w : FinPlace K) := if T.fin w = basicVec I w then 1 else C w
  have hB (w : FinPlace K) : 0 ≤ B w := by
    unfold B; split; exact zero_le_one; exact hC w
  have hBfin : Function.HasFiniteMulSupport B :=
    T.standard.mono fun w h => by simp [B,h]
  have hLocal (w : FinPlace K) (z : FiniteVector I w) : localWeight k (Place.fin w) z * ‖T.fin w z‖ ≤ B w := by
    unfold B
    split
    · rename_i test
      rw [test, basicVec]
      by_cases h : z ∈ integerVec I K (Place.fin w)
      · rw [indicator_of_mem h, localWeight_of_integer k w _ h]
        simp
      · rw [indicator_of_notMem h]
        simp
    · exact hFin w _
  exact ⟨D*∏ᶠ w,B w,mul_nonneg hD (finprod_nonneg hB),
    T.decay_of_bounds k D hD B hB hBfin hArch hLocal⟩

/-- Uniform polynomial decay of a family of genuine restricted tests:
a bounded archimedean Schwartz family, a common finite exceptional set,
and finitely many local functions at each exceptional place suffice. -/
theorem restrictedTest_uniform_heightBound (k : ℕ) (P : Set (RestrictedTest I K))
    (hA : Bornology.IsVonNBounded ℝ ((fun T=>T.arch) '' P))
    (S : Finset (FinPlace K))
    (hstandard : ∀ T∈P,∀ w∉S,T.fin w=basicVec I w)
    (hfinite : ∀ w∈S, ((fun T : RestrictedTest I K=>T.fin w) '' P).Finite) :
    ∃ C≥0,∀ T∈P,∀ x : I→Adele K, (∏ i : I,(x i).height^k)*‖T.eval x‖≤C := by
  obtain ⟨D,hD,hArch⟩ := arch_weight_bound_uniform k _ hA
  have hloc (w : FinPlace K) : ∃ B≥0,∀ T∈P,∀ z,localWeight k (Place.fin w) z*‖T.fin w z‖≤B := by
    by_cases hw : w∈S
    · let F := (fun T : RestrictedTest I K=>T.fin w) '' P
      have hT (f : F) : CompactLocallyConstant (Place.fin w) f.val := by
        obtain ⟨T,hT,he⟩ := f.property
        rw [←he]
        exact T.finite_test w
      choose B hB hb using fun f : F=>finite_weight_bound k w f.val (hT f)
      let : Fintype F := (hfinite w hw).fintype
      refine ⟨∑ f : F,B f,Finset.sum_nonneg fun f _=>hB f,?_⟩
      intro T hT z
      let f : F := ⟨T.fin w,⟨T,hT,rfl⟩⟩
      exact (hb f z).trans (Finset.single_le_sum (fun f _=>hB f) (Finset.mem_univ f))
    · refine ⟨1,zero_le_one,?_⟩
      intro T hT z
      rw [hstandard T hT w hw,basicVec]
      by_cases hz : z∈integerVec I K (Place.fin w)
      · rw [indicator_of_mem hz,localWeight_of_integer k w z hz]
        simp
      · rw [indicator_of_notMem hz]
        simp
  choose B hB hLoc using hloc
  let B' (w : FinPlace K) := if w∈S then B w else 1
  have hB' w : 0≤B' w := by by_cases h : w∈S <;> simp [B',h,hB]
  have hBfin : Function.HasFiniteMulSupport B' := by
    apply Set.Finite.subset S.finite_toSet
    intro w hw
    by_contra h
    exact hw (by simp [B',show w∉S from h])
  refine ⟨D*∏ᶠ w,B' w,mul_nonneg hD (finprod_nonneg hB'),?_⟩
  intro T hT x
  have hLocal (w : FinPlace K) (z : FiniteVector I w) : localWeight k (Place.fin w) z*‖T.fin w z‖≤B' w := by
    by_cases hw : w∈S
    · simpa [B',hw] using hLoc w T hT z
    · change _ ≤ (if w∈S then B w else 1)
      rw [if_neg hw,hstandard T hT w hw,basicVec]
      by_cases hz : z∈integerVec I K (Place.fin w)
      · rw [indicator_of_mem hz,localWeight_of_integer k w z hz]
        simp
      · rw [indicator_of_notMem hz]
        simp
  have hb := T.decay_of_bounds k D hD B' hB' hBfin
    (hArch T.arch ⟨T,hT,rfl⟩) hLocal x
  have hp : 0<heightPow k x := Finset.prod_pos fun i _=>pow_pos (Adele.height_pos (x i)) _
  rw [vectorDecayPow,Finset.prod_inv_distrib] at hb
  change heightPow k x*‖T.eval x‖≤_
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp (by simpa [heightPow,div_eq_mul_inv] using hb)

abbrev vectorDecay (x : I → Adele K) : ℝ := vectorDecayPow 3 x

section LatticeSum

theorem summable_vectorDecay :
    Summable (fun x : I → K => vectorDecay (diagVec I K x)) := by
  let f : I → K → ℝ := fun _ a => Adele.decay (algebraMap K (Adele K) a)
  have hf₀ (i : I) (a : K) : 0 ≤ f i a := Adele.decay_nonneg _
  change Summable fun x : I → K => ∏ i, f i (x i)
  exact summable_of_sum_le
    (fun x => Finset.prod_nonneg fun i _ => hf₀ i (x i))
    (ExtendedRiemannHypothesis.Activation.Arch.sum_pi_le f hf₀
      (fun _ => Adele.summable_decay K) (e := id) Function.injective_id)

private theorem schwartzBruhat_growth_power (k : ℕ) {f : (I → Adele K) → ℂ} (hf : f ∈ SchwartzBruhat I K) :
    Continuous f ∧ ∃ C ≥ 0, ∀ x : I → Adele K, ‖f x‖ ≤ C * vectorDecayPow k x := by
  refine Submodule.span_induction
    (p := fun f _ => Continuous f ∧ ∃ C ≥ 0, ∀ x, ‖f x‖ ≤ C * vectorDecayPow k x)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨T,rfl⟩
    exact ⟨T.continuous, T.decay k⟩
  · exact ⟨continuous_const, 0, le_rfl, fun x => by simp⟩
  · rintro f g _ _ ⟨hf,C,hC,hbound⟩ ⟨hg,D,hD,hbound'⟩
    refine ⟨hf.add hg, C + D, add_nonneg hC hD, fun x => ?_⟩
    simpa only [Pi.add_apply, add_mul] using (norm_add_le (f x) (g x)).trans
      (add_le_add (hbound x) (hbound' x))
  · rintro c f _ ⟨hf,C,hC,hbound⟩
    refine ⟨continuous_const.smul hf, ‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun x => ?_⟩
    simpa only [Pi.smul_apply, norm_smul, mul_assoc] using
      (mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg c))

/-- Every vector Schwartz–Bruhat function over a number field has arbitrary
polynomial decay in the product of its scalar adelic heights. -/
theorem schwartzBruhat_heightBound (k : ℕ) {f : (I → Adele K) → ℂ}
    (hf : f ∈ SchwartzBruhat I K) :
    ∃ C ≥ 0, ∀ x, (∏ i : I, (x i).height ^ k) * ‖f x‖ ≤ C := by
  obtain ⟨_, C, hC, bound⟩ := schwartzBruhat_growth_power k hf
  refine ⟨C,hC,fun x => ?_⟩
  have h := bound x
  have hp : 0 < ∏ i : I, (x i).height ^ k := Finset.prod_pos fun i _ => pow_pos (x i).height_pos _
  change ‖f x‖ ≤ C * ∏ i : I, ((x i).height ^ k)⁻¹ at h
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv] at h
  simpa only [mul_comm] using (le_div_iff₀ hp).mp h

/-- Full Schwartz–Bruhat tests have absolute rational lattice sums and continuous periodizations. -/
theorem schwartzBruhat_summation {f : (I → Adele K) → ℂ} (hf : f ∈ SchwartzBruhat I K) :
    Continuous f ∧ Continuous (vecPeriod I K f) ∧
      Summable (fun x : I → K => ‖f (diagVec I K x)‖) := by
  obtain ⟨hc, C, hC, h⟩ := schwartzBruhat_growth_power 3 hf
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
  unfold vectorDecay vectorDecayPow D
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
