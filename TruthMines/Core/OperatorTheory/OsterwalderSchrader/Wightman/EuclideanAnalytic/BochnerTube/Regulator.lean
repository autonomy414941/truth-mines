module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.AngularEnvelope

/-! Removal of the common positive time regulator on solid physical angular domains. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex
open scoped Topology BigOperators NNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

def physicalVertical {d : ℕ} (z : Fin d → ℂ) (t : ℂ) : Fin d → ℂ :=
  rayCutoff (realVectorCutoff (fun i => (z i).re)) (fun i => (z i).im) t

private theorem vertical_analytic {d : ℕ} (z : Fin d → ℂ) (t : ℂ) :
    AnalyticAt ℂ (physicalVertical z) t := by
  let X : ℂ →L[ℂ] (Fin d → ℂ) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight fun i => ((z i).im:ℂ)
  exact analyticAt_const.add (X.analyticAt t)

private theorem vertical_real {d : ℕ} (z : Fin d → ℂ) (t : ℝ) :
    physicalVertical z (t:ℂ) = realVectorCutoff (fun i => (z i).re + t*(z i).im) := by
  funext i
  simp [physicalVertical,rayCutoff,realVectorCutoff]

@[simp] private theorem vertical_I {d : ℕ} (z : Fin d → ℂ) : physicalVertical z I = z := by
  funext i
  apply Complex.ext
  · simp [physicalVertical,rayCutoff,realVectorCutoff,Complex.mul_re]
  · simp [physicalVertical,rayCutoff,realVectorCutoff,Complex.mul_im,mul_comm]

/-- An angular chart need not itself be convex in physical coordinates.
A single contained path shrinking every imaginary coordinate together
suffices for the exact identity theorem, also with Hilbert-valued germs. -/
theorem eq_of_real_along_physical_vertical {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {D : Set (Fin d → ℂ)} (hD : IsOpen D)
    {F G : (Fin d → ℂ) → H} (hF : DifferentiableOn ℂ F D) (hG : DifferentiableOn ℂ G D)
    (hEq : ∀ x : Fin d → ℝ, realVectorCutoff x ∈ D → F (realVectorCutoff x) = G (realVectorCutoff x))
    {z : Fin d → ℂ} (hLine : ∀ t ∈ Icc (0:ℝ) 1, physicalVertical z ((t:ℂ)*I) ∈ D) :
    F z = G z := by
  let p := physicalVertical z
  let V := p ⁻¹' D
  have hV : IsOpen V := hD.preimage (continuous_iff_continuousAt.mpr
    fun t => (vertical_analytic z t).continuousAt)
  let q (t : ℝ) : ℂ := (t:ℂ)*I
  let P := q '' Icc (0:ℝ) 1
  have hP : IsPreconnected P := (convex_Icc (0:ℝ) 1).isPreconnected.image q
    ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
  have hPV : P ⊆ V := by
    rintro _ ⟨t,ht,rfl⟩
    exact hLine t ht
  have h0P : (0:ℂ) ∈ P := ⟨0,by simp,by simp [q]⟩
  have hIP : I ∈ P := ⟨1,by simp,by simp [q]⟩
  let C := connectedComponentIn V 0
  have h0V := hPV h0P
  have hVC : IsOpen C := hV.connectedComponentIn
  have hCV : C ⊆ V := connectedComponentIn_subset _ _
  have h0C : (0:ℂ) ∈ C := mem_connectedComponentIn h0V
  have hIC : I ∈ C := hP.subset_connectedComponentIn h0P hPV hIP
  have hFa : DifferentiableOn ℂ (F ∘ p) C := by
    intro t ht
    exact (((hF (p t) (hCV ht)).differentiableAt (hD.mem_nhds (hCV ht))).comp t
      (vertical_analytic z t).differentiableAt).differentiableWithinAt
  have hGa : DifferentiableOn ℂ (G ∘ p) C := by
    intro t ht
    exact (((hG (p t) (hCV ht)).differentiableAt (hD.mem_nhds (hCV ht))).comp t
      (vertical_analytic z t).differentiableAt).differentiableWithinAt
  let s (n : ℕ) : ℂ := ((1/((n:ℝ)+1):ℝ):ℂ)
  have hS : Tendsto s atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0))
    change Tendsto (Complex.ofReal ∘ fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 (0:ℂ))
    simpa only [Complex.ofReal_zero] using h
  have hCl : (0:ℂ) ∈ closure ({t | (F ∘ p) t = (G ∘ p) t} \ {0}) := by
    apply mem_closure_of_tendsto hS
    filter_upwards [hS.eventually_mem (hV.mem_nhds h0V)] with n hn
    have he : p (s n) = realVectorCutoff (fun i => (z i).re + (1/((n:ℝ)+1))*(z i).im) :=
      vertical_real z _
    refine ⟨?_,?_⟩
    · change F (p (s n)) = G (p (s n))
      rw [he]
      exact hEq _ (he ▸ hn)
    · have hn' : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      simpa only [mem_singleton_iff,s,Complex.ofReal_eq_zero] using hn'.ne'
  have hh := (hFa.analyticOnNhd hVC).eqOn_of_preconnected_of_mem_closure
    (hGa.analyticOnNhd hVC) isPreconnected_connectedComponentIn h0C hCl hIC
  simpa only [Function.comp_apply,p,vertical_I] using hh
def rightArgumentDomain {k : ℕ} (A : Set (Fin k → ℝ)) : Set (Fin k → ℂ) :=
  {z | z∈positiveProductTube k ∧ (fun i => (z i).arg) ∈ A}

theorem rightArgumentDomain_open {k : ℕ} {A : Set (Fin k → ℝ)} (hA : IsOpen A) :
    IsOpen (rightArgumentDomain A) := by
  let P : Set (Fin k → ℂ) := positiveProductTube k
  have hP : IsOpen P := positiveProductTube_open k
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hZ : z ∈ P := hz.1
  have harg : ContinuousAt (fun w : Fin k → ℂ => fun i => (w i).arg) z := by
    apply continuousAt_pi.2
    intro i
    have hArg : ContinuousAt Complex.arg (z i) := Complex.continuousAt_arg (Or.inl (hz.1 i))
    have hEval : ContinuousAt (fun w : Fin k → ℂ => w i) z := (continuous_apply i).continuousAt
    exact hArg.comp_of_eq (f := fun w : Fin k → ℂ => w i) (x := z) hEval rfl
  filter_upwards [hP.mem_nhds hZ,harg.eventually_mem (hA.mem_nhds hz.2)] with w h1 h2
  exact ⟨h1,h2⟩

theorem arctan_slope {z : ℂ} (hz : 0 < z.re) : Real.arctan (z.im/z.re) = z.arg := by
  rw [← Complex.tan_arg]
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  exact Real.arctan_tan h.1 h.2

theorem abs_arctan_eq (x : ℝ) : |Real.arctan x| = Real.arctan |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx,abs_of_nonneg (by simpa using Real.arctan_mono hx)]
  · rw [abs_of_nonpos hx,abs_of_nonpos (by simpa using Real.arctan_mono hx),Real.arctan_neg]

def addCommonRealGap {d : ℕ} (a : ℝ) (z : Fin d → ℂ) : Fin d → ℂ :=
  fun j => z j+(a:ℂ)

theorem addCommonRealGap_analytic {d : ℕ} (a : ℝ) (z : Fin d → ℂ) :
    AnalyticAt ℂ (addCommonRealGap a) z := by
  exact analyticAt_id.add analyticAt_const

theorem addCommonRealGap_continuous {d : ℕ} (a : ℝ) :
    Continuous (addCommonRealGap (d := d) a) := continuous_id.add continuous_const

private theorem addCommonRealGap_eq_rayCutoff {d : ℕ} (a : ℝ) (z : Fin d→ℂ) :
    addCommonRealGap a z=rayCutoff z (fun _ => 1) (a:ℂ) := by
  funext i
  simp [addCommonRealGap,rayCutoff]

private theorem addCommonRealGap_inv {d : ℕ} (a : ℝ) (z : Fin d → ℂ) :
    addCommonRealGap a (addCommonRealGap (-a) z) = z := by
  rw [addCommonRealGap_eq_rayCutoff,addCommonRealGap_eq_rayCutoff]
  rw [rayCutoff_add]
  simp only [Complex.ofReal_neg,neg_add_cancel,rayCutoff_zero]

private theorem vertical_positive_re {d : ℕ} (z : Fin d → ℂ) (t : ℝ) (i : Fin d)
    (hz : 0 < (z i).re) : 0 < (physicalVertical z ((t:ℂ)*I) i).re := by
  simpa [physicalVertical,rayCutoff,realVectorCutoff,Complex.mul_re,Complex.mul_im] using hz


theorem rightArgumentDomain_vertical {k : ℕ} {A : Set (Fin k → ℝ)}
    (hSolid : ∀ b ∈ A, ∀ a : Fin k → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ A)
    {z : Fin k → ℂ} (hz : z ∈ rightArgumentDomain A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    physicalVertical z ((t:ℂ)*I) ∈ rightArgumentDomain A := by
  have hp (i : Fin k) := vertical_positive_re z t i (hz.1 i)
  refine ⟨hp,hSolid _ hz.2 _ ?_⟩
  intro i
  have hre : (physicalVertical z ((t:ℂ)*I) i).re = (z i).re := by
    simp [physicalVertical,rayCutoff,realVectorCutoff,Complex.mul_re,Complex.mul_im]
  have him : (physicalVertical z ((t:ℂ)*I) i).im = t*(z i).im := by
    simp [physicalVertical,rayCutoff,realVectorCutoff,Complex.mul_re,Complex.mul_im]
  rw [← arctan_slope (hp i),← arctan_slope (hz.1 i),abs_arctan_eq,abs_arctan_eq,hre,him,
    mul_div_assoc,abs_mul,abs_of_nonneg ht.1]
  exact Real.arctan_mono (mul_le_of_le_one_left (abs_nonneg _) ht.2)
def shiftedRegulatedChart {d : ℕ} (A : Set (Fin d → ℝ)) (ε : ℝ) : Set (Fin d → ℂ) :=
  addCommonRealGap (-ε) ⁻¹' rightArgumentDomain A

private theorem shiftedRegulatedChart_open {d : ℕ} {A : Set (Fin d→ℝ)} (hA : IsOpen A) (ε : ℝ) :
    IsOpen (shiftedRegulatedChart A ε) := (rightArgumentDomain_open hA).preimage (addCommonRealGap_continuous _)

private theorem physical_vertical_add_common {d : ℕ} (z : Fin d→ℂ) (a t : ℝ) :
    addCommonRealGap a (physicalVertical z ((t:ℂ)*I)) =
      physicalVertical (addCommonRealGap a z) ((t:ℂ)*I) := by
  funext i
  simp only [addCommonRealGap,physicalVertical,rayCutoff,realVectorCutoff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,add_zero,Complex.ofReal_add]
  ring

private theorem shiftedRegulatedChart_vertical {d : ℕ} {A : Set (Fin d→ℝ)}
    (hS : ∀ x ∈ A, ∀ y : Fin d → ℝ, (∀ i, |y i|≤|x i|) → y∈A)
    {ε : ℝ} {z : Fin d→ℂ} (hz : z∈shiftedRegulatedChart A ε) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    physicalVertical z ((t:ℂ)*I)∈shiftedRegulatedChart A ε := by
  change addCommonRealGap (-ε) (physicalVertical z ((t:ℂ)*I))∈rightArgumentDomain A
  rw [physical_vertical_add_common]
  exact rightArgumentDomain_vertical hS hz ht

private theorem rightArgument_exists_positive_regulator {d : ℕ} {A : Set (Fin d→ℝ)} (hA : IsOpen A)
    {z : Fin d→ℂ} (hz : z∈rightArgumentDomain A) :
    ∃ ε : ℝ, 0<ε ∧ z∈shiftedRegulatedChart A ε := by
  let f : ℝ→Fin d→ℂ := fun ε => addCommonRealGap (-ε) z
  have hf : Continuous f := by
    unfold f addCommonRealGap
    exact continuous_pi fun i => continuous_const.add (Complex.continuous_ofReal.comp continuous_neg)
  have h0 : f 0 = z := by funext i; simp [f,addCommonRealGap]
  have hN : f ⁻¹' rightArgumentDomain A∈𝓝 (0:ℝ) := by
    apply hf.continuousAt.preimage_mem_nhds
    rw [h0]
    exact (rightArgumentDomain_open hA).mem_nhds hz
  obtain ⟨δ,hδ,hδf⟩ := Metric.mem_nhds_iff.mp hN
  have he : (0:ℝ)<δ/2 := by positivity
  have hb : δ/2∈Metric.ball (0:ℝ) δ := by
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]
    linarith
  exact ⟨δ/2,he,hδf hb⟩

/-- Remove the common cutoff on the true angular chart. The unnormalized
analytic representatives agree on their shifted overlaps by a vertical
line from the original real distribution, not by assuming convergence
as the common regulator tends to zero. The same glued value remains
jointly continuous in the actual spatial parameters. -/
theorem actual_common_regulator_gluing {d : ℕ} {P : Type*} [TopologicalSpace P]
    {A : Set (Fin d→ℝ)} (hA : IsOpen A)
    (hS : ∀ x ∈ A, ∀ y : Fin d → ℝ, (∀ i, |y i|≤|x i|) → y∈A)
    (R : P → (Fin d→ℝ) → ℂ) (G : ℝ → P → (Fin d→ℂ) → ℂ)
    (hG : ∀ ε,0<ε → ∀ p, AnalyticOnNhd ℂ (G ε p) (shiftedRegulatedChart A ε))
    (hC : ∀ ε,0<ε → ContinuousOn (fun w : P×(Fin d→ℂ) => G ε w.1 w.2)
      ((univ : Set P) ×ˢ shiftedRegulatedChart A ε))
    (hR : ∀ ε,0<ε → ∀ p x, realVectorCutoff x∈shiftedRegulatedChart A ε → G ε p (realVectorCutoff x)=R p x) :
    ∃ W : P→(Fin d→ℂ)→ℂ,
      (∀ p, AnalyticOnNhd ℂ (W p) (rightArgumentDomain A)) ∧
      ContinuousOn (fun w : P×(Fin d→ℂ) => W w.1 w.2) ((univ : Set P) ×ˢ rightArgumentDomain A) ∧
      (∀ ε,0<ε → ∀ p, EqOn (W p) (G ε p) (shiftedRegulatedChart A ε)) := by
  classical
  have hAgree (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) (p : P) :
      EqOn (G ε p) (G δ p) (shiftedRegulatedChart A ε∩shiftedRegulatedChart A δ) := by
    intro z hz
    exact eq_of_real_along_physical_vertical ((shiftedRegulatedChart_open hA ε).inter (shiftedRegulatedChart_open hA δ))
      ((hG ε hε p).differentiableOn.mono inter_subset_left) ((hG δ hδ p).differentiableOn.mono inter_subset_right)
      (fun x hx => (hR ε hε p x hx.1).trans (hR δ hδ p x hx.2).symm)
      (fun t ht => ⟨shiftedRegulatedChart_vertical hS hz.1 ht,shiftedRegulatedChart_vertical hS hz.2 ht⟩)
  let W (p : P) (z : Fin d→ℂ) :=
    if h : ∃ ε : ℝ, 0<ε ∧ z∈shiftedRegulatedChart A ε then G h.choose p z else 0
  have hEq (ε : ℝ) (hε : 0<ε) (p : P) : EqOn (W p) (G ε p) (shiftedRegulatedChart A ε) := by
    intro z hz
    let e : ∃ δ : ℝ, 0<δ ∧ z∈shiftedRegulatedChart A δ := ⟨ε,hε,hz⟩
    simp only [W,dif_pos e]
    exact hAgree e.choose ε e.choose_spec.1 hε p ⟨e.choose_spec.2,hz⟩
  refine ⟨W,?_,?_,hEq⟩
  · intro p z hz
    obtain ⟨ε,hε,hz'⟩ := rightArgument_exists_positive_regulator hA hz
    apply (hG ε hε p z hz').congr
    filter_upwards [(shiftedRegulatedChart_open hA ε).mem_nhds hz'] with x hx
    exact (hEq ε hε p hx).symm
  · intro z hz
    obtain ⟨ε,hε,hz'⟩ := rightArgument_exists_positive_regulator hA hz.2
    have hO : IsOpen ((univ : Set P) ×ˢ shiftedRegulatedChart A ε) :=
      isOpen_univ.prod (shiftedRegulatedChart_open hA ε)
    have hzn := hO.mem_nhds (show z ∈ (univ : Set P) ×ˢ shiftedRegulatedChart A ε from ⟨mem_univ _,hz'⟩)
    apply ContinuousAt.continuousWithinAt
    apply ((hC ε hε z ⟨mem_univ _,hz'⟩).continuousAt hzn).congr
    filter_upwards [hzn] with x hx
    exact (hEq ε hε x.1 hx.2).symm
/-- The holomorphic reciprocal-regulator factor from the actual OS
stage, including the spatial comparison constant for this parameter. -/
def stageHolFactor {k : ℕ} (M : ℕ) (ε s : ℝ) (z : Fin k→ℂ) : ℂ :=
  (((1+∑ i,z i)/(k:ℂ))*((((k:ℝ)⁻¹+ε⁻¹)*s:ℝ):ℂ))^(M*k)

theorem stageHolFactor_analytic {k : ℕ} (M : ℕ) (ε s : ℝ) (z : Fin k→ℂ) :
    AnalyticAt ℂ (stageHolFactor M ε s) z := by
  let L : (Fin k→ℂ)→L[ℂ]ℂ := ∑ i : Fin k, ContinuousLinearMap.proj i
  have hL : (fun w : Fin k→ℂ => ∑ i,w i) = L := by
    funext w
    simp [L]
  have hSum : AnalyticAt ℂ (fun w : Fin k→ℂ => ∑ i,w i) z := by rw [hL]; exact L.analyticAt z
  unfold stageHolFactor
  simp_rw [div_eq_mul_inv]
  exact (((analyticAt_const.add hSum).mul analyticAt_const).mul analyticAt_const).pow _

theorem stageHolFactor_joint_continuous {k : ℕ} {P : Type*} [TopologicalSpace P]
    (M : ℕ) (ε : ℝ) {s : P→ℝ} (hS : Continuous s) :
    Continuous (fun w : P×(Fin k→ℂ) => stageHolFactor M ε (s w.1) w.2) := by
  unfold stageHolFactor
  have hL : Continuous (fun w : P×(Fin k→ℂ) => ∑ i,w.2 i) :=
    continuous_finset_sum _ (fun i _ => (continuous_apply i).comp continuous_snd)
  have hsR : Continuous (fun w : P×(Fin k→ℂ) => ((k:ℝ)⁻¹+ε⁻¹)*s w.1) :=
    continuous_const.mul (hS.comp continuous_fst)
  have hS' := Complex.continuous_ofReal.comp hsR
  exact (((continuous_const.add hL).div_const (k:ℂ)).mul hS').pow _

theorem norm_stageHolFactor {k : ℕ} (M : ℕ) {ε s : ℝ}
    (hε : 0<ε) (hs : 0≤s) (z : Fin k→ℂ) :
    ‖stageHolFactor M ε s z‖ =
      (‖(1+∑ i,z i)/(k:ℂ)‖*((k:ℝ)⁻¹+ε⁻¹)*s)^(M*k) := by
  have hQ : 0≤((k:ℝ)⁻¹+ε⁻¹)*s := by positivity
  unfold stageHolFactor
  rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hQ,mul_assoc]

/-- Pass from the genuine common-regulator angular envelopes to one
scalar stage with the actual unnormalized polynomial factors. The
quantitative bound holds for every regulator, not merely a sequence
along which a limit happened to be taken. -/
theorem actual_stage_from_normalized_envelopes {k : ℕ} {P : Type*} [TopologicalSpace P]
    {A : Set (Fin k→ℝ)} (hA : IsOpen A) (hS : ∀ x∈A,∀ y : Fin k→ℝ,(∀ i,|y i|≤|x i|) → y∈A)
    (M : ℕ) {s : P→ℝ} (hsc : Continuous s) (hs : ∀ p,0≤s p) (R : P→(Fin k→ℝ)→ℂ)
    (G : ℝ→P→(Fin k→ℂ)→ℂ)
    (hG : ∀ ε,0<ε → ∀ p, AnalyticOnNhd ℂ (G ε p) (rightArgumentDomain A))
    (hC : ∀ ε,0<ε → ContinuousOn (fun w : P×(Fin k→ℂ) => G ε w.1 w.2)
      ((univ : Set P) ×ˢ rightArgumentDomain A))
    (hReal : ∀ ε,0<ε → ∀ p x, realVectorCutoff x∈shiftedRegulatedChart A ε →
      stageHolFactor M ε (s p) (realVectorCutoff x)*G ε p (addCommonRealGap (-ε) (realVectorCutoff x))=R p x)
    {C : ℝ} (hBound : ∀ ε,0<ε → ∀ p z, z∈rightArgumentDomain A → ‖G ε p z‖≤C) :
    ∃ W : P→(Fin k→ℂ)→ℂ,
      (∀ p, AnalyticOnNhd ℂ (W p) (rightArgumentDomain A)) ∧
      ContinuousOn (fun w : P×(Fin k→ℂ) => W w.1 w.2) ((univ : Set P) ×ˢ rightArgumentDomain A) ∧
      (∀ p x, realVectorCutoff x∈rightArgumentDomain A → W p (realVectorCutoff x)=R p x) ∧
      ∀ ε,0<ε → ∀ p z, z∈rightArgumentDomain A →
        ‖W p (addCommonRealGap ε z)‖ ≤ C *
          (‖(1+∑ i,addCommonRealGap ε z i)/(k:ℂ)‖*((k:ℝ)⁻¹+ε⁻¹)*s p)^(M*k) := by
  let H (ε : ℝ) (p : P) (z : Fin k→ℂ) :=
    stageHolFactor M ε (s p) z*G ε p (addCommonRealGap (-ε) z)
  have hH (ε : ℝ) (hε : 0<ε) (p : P) :
      AnalyticOnNhd ℂ (H ε p) (shiftedRegulatedChart A ε) :=
    fun z hz => (stageHolFactor_analytic M ε (s p) z).mul
      (((hG ε hε p) (addCommonRealGap (-ε) z) hz).comp (addCommonRealGap_analytic (-ε) z))
  have hHc (ε : ℝ) (hε : 0<ε) :
      ContinuousOn (fun w : P×(Fin k→ℂ) => H ε w.1 w.2)
        ((univ : Set P) ×ˢ shiftedRegulatedChart A ε) := by
    have hL := stageHolFactor_joint_continuous (k := k) M ε hsc
    let J (w : P×(Fin k→ℂ)) := (w.1,addCommonRealGap (-ε) w.2)
    have hJ : Continuous J := continuous_fst.prodMk ((addCommonRealGap_continuous (-ε)).comp continuous_snd)
    have hJm : MapsTo J ((univ : Set P) ×ˢ shiftedRegulatedChart A ε)
        ((univ : Set P) ×ˢ rightArgumentDomain A) := fun w hw => ⟨mem_univ _,hw.2⟩
    exact hL.continuousOn.mul ((hC ε hε).comp hJ.continuousOn hJm)
  obtain ⟨W,hW,hWc,hE⟩ := actual_common_regulator_gluing hA hS R H hH hHc hReal
  refine ⟨W,hW,hWc,?_,?_⟩
  · intro p x hx
    obtain ⟨ε,hε,hz⟩ := rightArgument_exists_positive_regulator hA hx
    exact (hE ε hε p hz).trans (hReal ε hε p x hz)
  · intro ε hε p z hz
    have hInv : addCommonRealGap (-ε) (addCommonRealGap ε z)=z := by
      simpa only [neg_neg] using addCommonRealGap_inv (-ε) z
    have hshift : addCommonRealGap ε z∈shiftedRegulatedChart A ε := by
      change addCommonRealGap (-ε) (addCommonRealGap ε z)∈rightArgumentDomain A
      rwa [hInv]
    rw [hE ε hε p hshift]
    change ‖stageHolFactor M ε (s p) (addCommonRealGap ε z)*
      G ε p (addCommonRealGap (-ε) (addCommonRealGap ε z))‖ ≤ _
    rw [hInv,norm_mul,norm_stageHolFactor M hε (hs p),mul_comm C]
    have hp : 0≤s p := hs p
    exact mul_le_mul_of_nonneg_left (hBound ε hε p z hz) (by positivity)
theorem stageHolFactor_ne_zero {k : ℕ} (hk : 0<k) (M : ℕ) {e s : ℝ} (he : 0<e)
    (hs : 0<s) {z : Fin k→ℂ} (hz : ∀ i,0<(z i).re) : stageHolFactor M e s z≠0 := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have h₁ : (1+∑ i,z i:ℂ).re>0 := by
    have e : (∑ i,z i).re = ∑ i,(z i).re := map_sum Complex.reCLM _ _
    rw [Complex.add_re,Complex.one_re,e]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hz i).le)
  have h₂ : (1+∑ i,z i:ℂ)≠0 := by
    intro e; simp only [e,Complex.zero_re,lt_self_iff_false] at h₁
  have h₃ : 0<((k:ℝ)⁻¹+e⁻¹)*s := by positivity
  unfold stageHolFactor
  exact pow_ne_zero _ (mul_ne_zero (div_ne_zero h₂ (by exact_mod_cast hk.ne')) (by exact_mod_cast h₃.ne'))

/-- The exact first positive angular domain in OS II: the open `ℓ¹`
angle ball of radius `π/2` in the physical complex gap variables. -/
def firstAngleBase (k : ℕ) : Set (Fin k→ℝ) := {a | ∑ i, |a i| < Real.pi/2}

abbrev firstAngularDomain (k : ℕ) := rightArgumentDomain (firstAngleBase k)

theorem firstAngleBase_open (k : ℕ) : IsOpen (firstAngleBase k) :=
  isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).abs) continuous_const

theorem firstAngularDomain_open (k : ℕ) : IsOpen (firstAngularDomain k) :=
  rightArgumentDomain_open (firstAngleBase_open k)

theorem firstAngleBase_solid (k : ℕ) : ∀ x ∈ firstAngleBase k,
    ∀ y : Fin k→ℝ, (∀ i, |y i|≤|x i|) → y ∈ firstAngleBase k := by
  intro x hx y hy
  exact (Finset.sum_le_sum fun i _ => hy i).trans_lt hx

theorem realVectorCutoff_firstAngularDomain {k : ℕ} (t : Fin k→ℝ)
    (ht : ∀ i,0<t i) : realVectorCutoff t ∈ firstAngularDomain k := by
  refine ⟨realVectorCutoff_mem ht,?_⟩
  change ∑ i, |(realVectorCutoff t i).arg| < Real.pi/2
  have he (i : Fin k) : (realVectorCutoff t i).arg=0 := Complex.arg_ofReal_of_nonneg (ht i).le
  simp only [he,abs_zero,Finset.sum_const_zero]
  positivity

/-- Remove an actual regulated log-envelope family on any open solid angular
base, using its precise real exponential trace and the common regulator gluing. -/
theorem actual_stage_from_physical_envelopes {k : ℕ} {P : Type*} [TopologicalSpace P]
    (hk : 0<k) {U : Set (Fin k→ℝ)} (hA : IsOpen U)
    (hSolid : ∀ x∈U,∀ y : Fin k→ℝ,(∀ i,|y i|≤|x i|) → y∈U)
    (M : ℕ) {s : P→ℝ} (hsc : Continuous s) (hs : ∀ p,0<s p)
    (R : P→(Fin k→ℝ)→ℂ) {C : ℝ}
    (hV : ∀ e:ℝ,0<e → ∃ V : P→(Fin k→ℂ)→ℂ,
      (∀ p,AnalyticOnNhd ℂ (V p) (rightArgumentDomain U)) ∧
      ContinuousOn (fun w : P×(Fin k→ℂ) => V w.1 w.2) ((univ : Set P) ×ˢ rightArgumentDomain U) ∧
      (∀ p (x : RealLog k),V p (fun i => ((Real.exp (x i):ℝ):ℂ)) =
        R p (fun i => Real.exp (x i)+e) /
          stageHolFactor M e (s p) (realVectorCutoff (fun i => Real.exp (x i)+e))) ∧
      ∀ p z,z∈rightArgumentDomain U→‖V p z‖≤C) :
    ∃ W : P→(Fin k→ℂ)→ℂ,
      (∀ p,AnalyticOnNhd ℂ (W p) (rightArgumentDomain U)) ∧
      ContinuousOn (fun w : P×(Fin k→ℂ) => W w.1 w.2) ((univ : Set P) ×ˢ rightArgumentDomain U) ∧
      (∀ p x,realVectorCutoff x∈rightArgumentDomain U → W p (realVectorCutoff x)=R p x) ∧
      ∀ e,0<e → ∀ p z,z∈rightArgumentDomain U →
        ‖W p (addCommonRealGap e z)‖≤C*
          (‖(1+∑ i,addCommonRealGap e z i)/(k:ℂ)‖*((k:ℝ)⁻¹+e⁻¹)*s p)^(M*k) := by
  classical
  choose W hWa hWj hWr hWb using fun e : {e : ℝ // 0<e} => hV e.1 e.2
  let G (e : ℝ) : P→(Fin k→ℂ)→ℂ := if h : 0<e then W ⟨e,h⟩ else 0
  have hG₁ (e : ℝ) (he : 0<e) : G e=W ⟨e,he⟩ := by simp [G,he]
  apply actual_stage_from_normalized_envelopes hA hSolid M hsc (fun p => (hs p).le) R G
  · intro e he
    rw [hG₁ e he]
    exact hWa _
  · intro e he
    rw [hG₁ e he]
    exact hWj _
  · intro e he p x hx
    let t : RealLog k := WithLp.toLp 2 (fun i : Fin k => Real.log (x i-e))
    have hxq : addCommonRealGap (-e) (realVectorCutoff x)∈rightArgumentDomain U := hx
    have hX (i : Fin k) : 0<x i-e := by
      have hh := hxq.1 i
      change 0<(addCommonRealGap (-e) (realVectorCutoff x) i).re at hh
      simpa [addCommonRealGap,realVectorCutoff,sub_eq_add_neg] using hh
    have ht (i : Fin k) : Real.exp (t i)=x i-e := Real.exp_log (hX i)
    have hShiftEq : addCommonRealGap (-e) (realVectorCutoff x) = fun i => ((Real.exp (t i):ℝ):ℂ) := by
      funext i
      rw [ht]
      simp [addCommonRealGap,realVectorCutoff,sub_eq_add_neg]
    have hEq : (fun i => Real.exp (t i)+e)=x := by
      funext i
      simp only [ht,sub_add_cancel]
    have hxP (i : Fin k) : 0<(realVectorCutoff x i).re := by
      change 0<x i
      linarith [hX i]
    rw [hG₁ e he,hShiftEq,hWr ⟨e,he⟩ p t]
    rw [hEq]
    field_simp [stageHolFactor_ne_zero hk M he (hs p) hxP]
  · intro e he
    rw [hG₁ e he]
    exact hWb _

/-- A holomorphic function on the actual first angular chart is fixed
by its restriction to the positive real gaps. -/
theorem firstAngularDomain_unique {k : ℕ} {F G : (Fin k→ℂ)→ℂ}
    (hF : AnalyticOnNhd ℂ F (firstAngularDomain k))
    (hG : AnalyticOnNhd ℂ G (firstAngularDomain k))
    (hReal : ∀ t : Fin k→ℝ,(∀ i,0<t i) → F (realVectorCutoff t)=G (realVectorCutoff t)) :
    EqOn F G (firstAngularDomain k) := by
  intro z hz
  exact eq_of_real_along_physical_vertical (firstAngularDomain_open k)
    hF.differentiableOn hG.differentiableOn (fun x hx => hReal x hx.1)
    (fun t ht => rightArgumentDomain_vertical (firstAngleBase_solid k) hz ht)

theorem first_OS_stage_from_normalized_axes {k : ℕ} (hk : 0<k) {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] (M : ℕ)
    (s : P→ℝ) (hsc : Continuous s) (hs : ∀ p,0<s p)
    (R : P→(Fin k→ℝ)→ℂ)
    (A : ℝ→Fin k→P→RealLog k→ℂ→ℂ) {C : ℝ} (hC : 0≤C)
    (hReal : ∀ e,0<e → ∀ i p (x : RealLog k),
      A e i p x (x i:ℂ)=R p (fun j => Real.exp (x j)+e) /
        stageHolFactor M e (s p) (realVectorCutoff (fun j => Real.exp (x j)+e)))
    (hIgnore : ∀ e,0<e → ∀ i p x y z,(∀ j : Fin k,j≠i → x j=y j) → A e i p x z=A e i p y z)
    (hA : ∀ e,0<e → ∀ i p x,DifferentiableOn ℂ (A e i p x) {z | |z.im|<Real.pi/2})
    (hCont : ∀ e,0<e → ∀ (i : Fin k) (p : P) (a : ℝ), |a|<Real.pi/2 →
      Continuous (fun x : RealLog k => A e i p x ((x i:ℂ)+(a:ℂ)*I)))
    (hG : ∀ e,0<e → ∀ x : RealLog k,
      Continuous (fun p => R p (fun j => Real.exp (x j)+e) /
        stageHolFactor M e (s p) (realVectorCutoff (fun j => Real.exp (x j)+e))))
    (hNorm : ∀ e,0<e → ∀ i p x z, |z.im|<Real.pi/2 → ‖A e i p x z‖≤C) :
    let U := firstAngleBase k
    ∃ W : P→(Fin k→ℂ)→ℂ,
      (∀ p,AnalyticOnNhd ℂ (W p) (rightArgumentDomain U)) ∧
      ContinuousOn (fun w : P×(Fin k→ℂ) => W w.1 w.2) ((univ : Set P) ×ˢ rightArgumentDomain U) ∧
      (∀ p x,realVectorCutoff x∈rightArgumentDomain U → W p (realVectorCutoff x)=R p x) ∧
      ∀ e,0<e → ∀ p z,z∈rightArgumentDomain U →
        ‖W p (addCommonRealGap e z)‖≤C*
          (‖(1+∑ i,addCommonRealGap e z i)/(k:ℂ)‖*((k:ℝ)⁻¹+e⁻¹)*s p)^(M*k) := by
  classical
  let U := firstAngleBase k
  let g (e : ℝ) (p : P) (x : RealLog k) := R p (fun j => Real.exp (x j)+e) /
    stageHolFactor M e (s p) (realVectorCutoff (fun j => Real.exp (x j)+e))
  have hV (e : ℝ) (he : 0<e) : ∃ V : P→(Fin k→ℂ)→ℂ,
      (∀ p,AnalyticOnNhd ℂ (V p) (rightArgumentDomain U)) ∧
      ContinuousOn (fun w : P×(Fin k→ℂ) => V w.1 w.2) ((univ : Set P) ×ˢ rightArgumentDomain U) ∧
      (∀ p x,V p (fun i => ((Real.exp (x i):ℝ):ℂ))=g e p x) ∧
      ∀ p z,z∈rightArgumentDomain U→‖V p z‖≤C := by
    obtain ⟨V,hV,hJ,hE,hB⟩ := actual_first_physical_center_envelope hk
      (by positivity : 0 < Real.pi/2) (A e) (g e) (hReal e he)
      (hIgnore e he) (hA e he) (hCont e he) (hG e he) hC (hNorm e he)
    exact ⟨V,hV,hJ,hE,hB⟩
  exact actual_stage_from_physical_envelopes hk (firstAngleBase_open k)
    (firstAngleBase_solid k) M hsc hs R hV

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
