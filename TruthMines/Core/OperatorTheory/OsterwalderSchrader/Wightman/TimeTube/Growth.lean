module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.Absolute
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The original OS II linear arity growth bound

Coordinate mixed derivatives in the existing OS growth norm bound
all common-ray derivative tests. The radial Haar estimate has linear
decay order and an explicit uniform dimension-dependent coefficient.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Complex
open scoped Topology BigOperators SchwartzMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

open Schwinger

private theorem axis_coordinate_eq {n : ℕ} (a b : Fin n × Fin 4) :
    coordinateAxis a b.1 b.2=if b=a then 1 else 0 := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨p,q⟩
  by_cases h : p=i
  · subst p
    simp [coordinateAxis,EuclideanSpace.single, PiLp.single_apply]
  · have hc : (p,q)≠(i,j) := fun h' => h (congrArg Prod.fst h')
    simp [coordinateAxis,Function.update_of_ne h,hc]

private theorem coordinate_decompose {n : ℕ} (v : Fin n→Euclidean4) :
    v=∑ a : Fin n × Fin 4,v a.1 a.2 • coordinateAxis a := by
  classical
  ext i j
  simp only [Finset.sum_apply,Pi.smul_apply]
  change v i j = PiLp.projₗ (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 4 => ℝ) j (∑ a : Fin n × Fin 4, v a.1 a.2 • coordinateAxis a i)
  rw [map_sum]
  change v i j=∑ a : Fin n × Fin 4,v a.1 a.2 * coordinateAxis a i j
  rw [Finset.sum_eq_single (i,j)]
  · simp [axis_coordinate_eq (b:=(i,j))]
  · intro a ha h
    rw [axis_coordinate_eq a (i,j),if_neg (Ne.symm h),mul_zero]
  · simp

/-- A coordinate-wise bound on the mixed derivative determines its
Fréchet operator norm, with the exact dimension-to-the-order factor. -/
private theorem derivative_norm_osWeight_bound {n s b : ℕ} (f : Test n) (hb : b ≤ s)
    (x : Fin n→Euclidean4) :
    osWeight s x*‖iteratedFDeriv ℝ b (f : (Fin n→Euclidean4)→ℂ) x‖ ≤
      (4*(n:ℝ))^b*osGrowthNorm s f := by
  classical
  let T := iteratedFDeriv ℝ b (f : (Fin n→Euclidean4)→ℂ) x
  let M := osGrowthNorm s f/osWeight s x
  have hw : 0 < osWeight s x := by
    unfold osWeight
    exact pow_pos (Real.sqrt_pos.mpr (by positivity)) _
  have hM : 0 ≤ M := div_nonneg (osGrowthNorm_nonneg _ _) hw.le
  have hAxis (r : Fin b→Fin n × Fin 4) : ‖T (fun i=>coordinateAxis (r i))‖ ≤ M := by
    apply (le_div_iff₀ hw).mpr
    rw [mul_comm]
    exact osGrowthNorm_ge_weightedDerivative f hb x r
  have hOp : ‖T‖ ≤ (4*(n:ℝ))^b*M := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    let g (i : Fin b) (a : Fin n × Fin 4) := v i a.1 a.2 • coordinateAxis a
    have e : T v = ∑ r : Fin b→Fin n×Fin 4,
        (∏ i : Fin b,v i (r i).1 (r i).2) • T (fun i=>coordinateAxis (r i)) := by
      have hv : v=fun i=>∑ a,g i a := funext fun i=>coordinate_decompose (v i)
      conv_lhs => rw [hv]
      rw [show T (fun i=>∑ a,g i a) = ∑ r : Fin b→Fin n×Fin 4,T (fun i=>g i (r i)) from
        T.toMultilinearMap.map_sum g]
      apply Finset.sum_congr rfl
      intro r hr
      exact T.toMultilinearMap.map_smul_univ _ _
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have hTerm (r : Fin b→Fin n×Fin 4) :
        ‖(∏ i : Fin b,v i (r i).1 (r i).2) • T (fun i=>coordinateAxis (r i))‖ ≤
          (∏ i : Fin b,‖v i‖)*M := by
      rw [norm_smul,norm_prod]
      apply mul_le_mul _ (hAxis r) (norm_nonneg _) (by positivity)
      apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>?_ )
      exact (PiLp.norm_apply_le (v i (r i).1) (r i).2).trans (norm_le_pi_norm (v i) (r i).1)
    refine (Finset.sum_le_sum fun r _=>hTerm r).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    rw [show (n:ℝ)*4=4*(n:ℝ) by ring]
    ring
  change osWeight s x*‖T‖ ≤ _
  refine (mul_le_mul_of_nonneg_left hOp hw.le).trans_eq ?_
  dsimp [M]
  field_simp

private theorem norm_pow_le_osWeight {n a s : ℕ} (h : a ≤ s) (x : Fin n→Euclidean4) :
    ‖x‖^a ≤ osWeight s x := by
  let y := Real.sqrt (1+∑ i : Fin n,‖x i‖^2)
  have hy : 1 ≤ y := by
    dsimp [y]
    apply (Real.le_sqrt zero_le_one (by positivity)).2
    nlinarith [Finset.sum_nonneg (fun i (_:i∈Finset.univ)=>(sq_nonneg ‖x i‖))]
  have hB : ‖x‖ ≤ y := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hy)).2
    intro i
    dsimp [y]
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
    linarith [Finset.single_le_sum (f:=fun i : Fin n=>‖x i‖^2)
      (fun j _=>sq_nonneg ‖x j‖) (Finset.mem_univ i)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hB a).trans (pow_le_pow_right₀ hy h)

private theorem schwartz_seminorm_from_os_growth {n s a b : ℕ} (ha : a ≤ s) (hb : b ≤ s) (f : Test n) :
    SchwartzMap.seminorm ℂ a b f ≤ (4*(n:ℝ))^b*osGrowthNorm s f := by
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (by positivity [osGrowthNorm_nonneg s f])
  intro x
  exact (mul_le_mul_of_nonneg_right (norm_pow_le_osWeight ha x) (norm_nonneg _)).trans
    (derivative_norm_osWeight_bound f hb x)


private def radialKernel (d : ℕ) (r : ℝ) : ℝ := r^(d-1)*((1+r)^(d+1))⁻¹

private theorem radial_le_invSq {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    radialKernel d r ≤ (1+r)^(-2:ℝ) := by
  have hP : 0 < (1+r:ℝ) := by positivity
  rw [radialKernel,Real.rpow_neg hP.le,show (2:ℝ)=(2:ℕ) from rfl,Real.rpow_natCast]
  have hD : d+1=(d-1)+2 := by omega
  have hbr : r^(d-1) ≤ (1+r)^(d-1) := pow_le_pow_left₀ hr.le (by linarith) _
  refine (mul_le_mul_of_nonneg_right hbr (by positivity)).trans_eq ?_
  rw [hD]
  rw [pow_add,mul_inv_rev]
  have h0 : (1+r)^(d-1)≠0 := by positivity
  field_simp

private theorem radial_small {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    radialKernel d r ≤ 1 := by
  have h := radial_le_invSq hd hr.1
  rw [Real.rpow_neg (by linarith [hr.1] : 0 ≤ 1+r),show (2:ℝ)=(2:ℕ) from rfl,Real.rpow_natCast] at h
  apply h.trans
  rw [←inv_one]
  exact inv_anti₀ zero_lt_one (one_le_pow₀ (by linarith [hr.1]))

private theorem radial_large {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : r∈Ioi (1:ℝ)) :
    radialKernel d r ≤ r^(-2:ℝ) := by
  have h0 : 0 < r := zero_lt_one.trans hr
  have h := radial_le_invSq hd h0
  apply h.trans
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+r),Real.rpow_neg h0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos h0 _) (Real.rpow_le_rpow h0.le (by linarith) (by norm_num))

private theorem radial_integral_le_two {d : ℕ} (hd : 1 ≤ d) :
    IntegrableOn (radialKernel d) (Ioi 0) ∧ (∫ r in Ioi (0:ℝ),radialKernel d r) ≤ 2 := by
  have hA : IntegrableOn (fun _ : ℝ=>(1:ℝ)) (Ioc 0 1) := intervalIntegrable_const.1
  have hB : IntegrableOn (fun r : ℝ=>r^(-2:ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hC : ContinuousOn (radialKernel d) (Ioi (0:ℝ)) := by
    apply ContinuousOn.mul (continuous_id.pow _).continuousOn
    apply ContinuousOn.inv₀ ((continuous_const.add continuous_id).pow _).continuousOn
    intro x hx
    apply pow_ne_zero
    change 1+x≠0
    linarith [show 0 < x from hx]
  have hPos (r : ℝ) (hr : 0 < r) : 0 ≤ radialKernel d r := by unfold radialKernel; positivity
  have hC₁ := hC.mono (show Ioc (0:ℝ) 1 ⊆ Ioi (0:ℝ) from fun _ hx=>hx.1)
  have hC₂ := hC.mono (show Ioi (1:ℝ) ⊆ Ioi (0:ℝ) from fun x hx=>show 0 < x from zero_lt_one.trans (show 1 < x from hx))
  have hI₁ : IntegrableOn (radialKernel d) (Ioc (0:ℝ) 1) := by
    apply hA.mono' (hC₁.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hPos x hx.1)]
    exact radial_small hd hx
  have hI₂ : IntegrableOn (radialKernel d) (Ioi (1:ℝ)) := by
    apply hB.mono' (hC₂.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hPos x (zero_lt_one.trans hx))]
    exact radial_large hd hx
  have hCover : Ioc (0:ℝ) 1 ∪ Ioi 1=Ioi 0 := by
    ext x
    change ((0 < x ∧ x ≤ 1) ∨ 1 < x) ↔ 0 < x
    constructor
    · rintro (h|h) <;> linarith
    · intro h
      by_cases h' : x ≤ 1
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr (lt_of_not_ge h')
  have hDis : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := Set.disjoint_left.2 fun x a b=>not_lt_of_ge a.2 b
  refine ⟨by simpa only [hCover] using hI₁.union hI₂,?_⟩
  rw [←hCover,setIntegral_union hDis measurableSet_Ioi hI₁ hI₂]
  have h₁ := setIntegral_mono_on hI₁ hA measurableSet_Ioc (fun x hx=>radial_small hd hx)
  have h₂ := setIntegral_mono_on hI₂ hB measurableSet_Ioi (fun x hx=>radial_large hd hx)
  have h11 : (∫ _ : ℝ in Ioc (0:ℝ) 1,(1:ℝ))=1 := by simp [integral_const,Real.volume_Ioc]
  have h22 : (∫ r : ℝ in Ioi (1:ℝ),r^(-2:ℝ))=1 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  rw [h11] at h₁
  rw [h22] at h₂
  linarith


private theorem volumeBall_abs (n : ℕ) :
    (volume : Measure (Fin n→Euclidean4)).real (ball 0 1)=
      ((volume : Measure Euclidean4).real (ball 0 1))^n := by
  rw [Measure.real_def,MeasureTheory.volume_pi_ball _ zero_lt_one]
  simp only [Pi.zero_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow,
    Measure.real_def]

/-- Explicit linear radial decay exponent and controlled Haar L¹ mass
in the genuine (block-supremum) norm on absolute spacetime variables. -/
private theorem absolute_radial_weight_bound (n : ℕ) (hn : 0 < n) :
    Integrable (fun X : Fin n→Euclidean4=> ((1+‖X‖)^((4*n)+1))⁻¹) ∧
      (∫ X : Fin n→Euclidean4,((1+‖X‖)^((4*n)+1))⁻¹) ≤
        (8*(n:ℝ))*((volume : Measure Euclidean4).real (ball 0 1))^n := by
  let E := Fin n→Euclidean4
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  letI : (volume : Measure Euclidean4).IsAddHaarMeasure := by
    rw [←(EuclideanSpace.basisFun (Fin 4) ℝ).addHaar_eq_volume]
    infer_instance
  letI : (volume : Measure E).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have hdim : Module.finrank ℝ E=4*n := by
    dsimp [E]
    rw [Module.finrank_pi_fintype]
    simp [finrank_euclideanSpace_fin,mul_comm]
  have hdim' : 1 ≤ 4*n := by omega
  obtain ⟨hi,hI⟩ := radial_integral_le_two hdim'
  let G (r : ℝ) := ((1+r)^((4*n)+1))⁻¹
  refine ⟨?_,?_⟩
  · change Integrable (fun X : E=>G ‖X‖)
    rw [integrable_fun_norm_addHaar (volume : Measure E),hdim]
    exact hi
  · change (∫ X : E,G ‖X‖) ≤ _
    rw [integral_fun_norm_addHaar (volume : Measure E),hdim,volumeBall_abs,nsmul_eq_mul,smul_eq_mul]
    change ((4*n:ℕ):ℝ)*((((volume : Measure Euclidean4).real (ball 0 1))^n)*
      (∫ r in Ioi (0:ℝ),radialKernel (4*n) r)) ≤ _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (by positivity)) (by positivity)).trans_eq ?_
    push_cast
    ring


section DerivativeBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem timeGradient_seminorm_le (d : E) (f : 𝓢(E,ℂ)) (a b : ℕ) :
    SchwartzMap.seminorm ℂ a b (timeGradient d f) ≤ ‖d‖*SchwartzMap.seminorm ℂ a (b+1) f := by
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (by positivity)
  intro x
  let g := SchwartzMap.fderivCLM ℂ E ℂ f
  have he : (timeGradient d f : E→ℂ)=fun x=>g x d := by
    funext x
    rfl
  rw [he]
  have hG := norm_iteratedFDeriv_clm_apply_const (c:=d) (n:=b) (x:=x) ((g.smooth b).contDiffAt) le_rfl
  have hN :
      ‖iteratedFDeriv ℝ b (g : E→(E→L[ℝ]ℂ)) x‖=‖iteratedFDeriv ℝ (b+1) (f : E→ℂ) x‖ := by
    exact norm_iteratedFDeriv_fderiv
  rw [hN] at hG
  calc
    _ ≤ ‖x‖^a*(‖d‖*‖iteratedFDeriv ℝ (b+1) (f : E→ℂ) x‖) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    _ = ‖d‖*(‖x‖^a*‖iteratedFDeriv ℝ (b+1) (f : E→ℂ) x‖) := by ring
    _ ≤ ‖d‖*SchwartzMap.seminorm ℂ a (b+1) f :=
      mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ a (b+1) f x) (norm_nonneg _)

private theorem iteratedTimeTests_seminorm_le {k : ℕ} (K : Regulator k E) (f : 𝓢(E,ℂ)) (a : ℕ) :
    ∀ j b, SchwartzMap.seminorm ℂ a b (iteratedTimeTests K f j) ≤
      ‖K.lift (fun _=>1)‖^j*SchwartzMap.seminorm ℂ a (b+j) f := by
  intro j
  induction j with
  | zero => intro b; simp [iteratedTimeTests]
  | succ j ih =>
    intro b
    have h := timeGradient_seminorm_le (K.lift (fun _=>1)) (iteratedTimeTests K f j) a b
    change SchwartzMap.seminorm ℂ a b (iteratedTimeTests K f (j+1)) ≤ _ at h
    refine (h.trans (mul_le_mul_of_nonneg_left (ih (b+1)) (norm_nonneg _))).trans_eq ?_
    rw [show b+1+j=b+(j+1) by omega,pow_succ,←mul_assoc,mul_comm ‖K.lift (fun _=>1)‖]

end DerivativeBounds
private theorem weightedSchwartz_point_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : 𝓢(E,ℂ)) (r : ℕ) (x : E) :
    (1+‖x‖)^r*‖f x‖ ≤ 2^r*(SchwartzMap.seminorm ℂ 0 0 f+SchwartzMap.seminorm ℂ r 0 f) := by
  have hX : 1+‖x‖ ≤ 2*max 1 ‖x‖ := by linarith [le_max_left (1:ℝ) ‖x‖,le_max_right (1:ℝ) ‖x‖]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hX r) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases h : ‖x‖ ≤ 1
  · rw [max_eq_left h,one_pow,one_mul]
    exact (SchwartzMap.norm_le_seminorm ℂ f x).trans (le_add_of_nonneg_right (apply_nonneg _ _))
  · rw [max_eq_right (le_of_not_ge h)]
    exact (SchwartzMap.norm_pow_mul_le_seminorm ℂ f r x).trans (le_add_of_nonneg_left (apply_nonneg _ _))

private def blockBallMass : ℝ := (volume : Measure Euclidean4).real (ball 0 1)

private def wickCoordinateCost (k : ℕ) : ℝ := (1+(k:ℝ))*(4*((k+1:ℕ):ℝ))

private def weightedWickCost (M k : ℕ) : ℝ :=
  2^(2*M*k+4*(k+1)+1) * (2 * wickCoordinateCost k^(M*k+1)) *
    (8*((k+1:ℕ):ℝ))*blockBallMass^(k+1)

private theorem absolute_iterated_weighted_L1 (F : TimeTubeFamily) (k : ℕ) (f : Test (k+1))
    {j : ℕ} (hj : j ≤ F.order*k+1) :
    (∫ x,(1+‖x‖)^(2*F.order*k)*‖iteratedTimeTests (absoluteRegulator F k) f j x‖) ≤
      weightedWickCost F.order k * osGrowthNorm ((k+1)*(2*F.order+5)) f := by
  let n := k+1
  let p := F.order*k
  let q := 4*n+1
  let r := 2*p+q
  let S := osGrowthNorm (n*(2*F.order+5)) f
  let G := absoluteRegulator F k
  let g := iteratedTimeTests G f j
  let L := (1+(k:ℝ))*(4*(n:ℝ))
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  have hL : 1 ≤ L := by dsimp [L]; nlinarith
  have hR : r ≤ n*(2*F.order+5) := by
    dsimp [r,p,q,n]
    nlinarith
  have hJ : j ≤ n*(2*F.order+5) := by
    dsimp [n]
    nlinarith
  have hOne (a : ℕ) (ha : a ≤ n*(2*F.order+5)) : SchwartzMap.seminorm ℂ a 0 g ≤ L^(p+1)*S := by
    have hS := schwartz_seminorm_from_os_growth ha hJ f
    have h0 := iteratedTimeTests_seminorm_le G f a j 0
    simp only [zero_add] at h0
    refine h0.trans ?_
    have hi : ‖G.lift (fun _=>1)‖^j ≤ (1+(k:ℝ))^j :=
      pow_le_pow_left₀ (norm_nonneg _) (show ‖G.lift (fun _=>1)‖ ≤ 1+(k:ℝ) by
        change ‖absoluteTimeLift k (fun _=>1)‖ ≤ _
        exact (absolute_constant_gap_lift_norm k).trans (by linarith)) _
    have hv : 0 ≤ (4*(n:ℝ))^j*S := by positivity [osGrowthNorm_nonneg (n*(2*F.order+5)) f]
    calc
      _ ≤ ((1+(k:ℝ))^j)*((4*(n:ℝ))^j*S) :=
        mul_le_mul hi hS (apply_nonneg _ _) (by positivity)
      _ = L^j*S := by simp only [L,mul_pow]; ring
      _ ≤ L^(p+1)*S := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hj)
        (osGrowthNorm_nonneg _ _)
  let P := (2:ℝ)^r*(2*L^(p+1))*S
  have hP : 0 ≤ P := by dsimp [P]; positivity [osGrowthNorm_nonneg (n*(2*F.order+5)) f]
  have hB (x : Fin n→Euclidean4) : (1+‖x‖)^r*‖g x‖ ≤ P := by
    refine (weightedSchwartz_point_bound g r x).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (hOne 0 (Nat.zero_le _)) (hOne r hR)) (by positivity)).trans_eq ?_)
    dsimp [P]
    ring
  obtain ⟨hI,hV⟩ := absolute_radial_weight_bound n (by dsimp [n]; omega)
  have hPoint (x : Fin n→Euclidean4) : (1+‖x‖)^(2*p)*‖g x‖ ≤ P * ((1+‖x‖)^q)⁻¹ := by
    calc
      _ = ((1+‖x‖)^r*‖g x‖)*((1+‖x‖)^q)⁻¹ := by
        change _ = ((1+‖x‖)^(2*p+q)*‖g x‖)*((1+‖x‖)^q)⁻¹
        rw [pow_add]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hB x) (by positivity)
  rw [show 2*F.order*k=2*p by dsimp [p]; ring]
  change (∫ x:Fin n→Euclidean4,(1+‖x‖)^(2*p)*‖g x‖) ≤ _
  calc
    _ ≤ P*(∫ x:Fin n→Euclidean4,((1+‖x‖)^q)⁻¹) := by
      rw [←integral_const_mul]
      exact integral_mono_of_nonneg (Eventually.of_forall (fun _=>by positivity))
        (hI.const_mul P) (Eventually.of_forall hPoint)
    _ ≤ P*((8*(n:ℝ))*blockBallMass^n) := mul_le_mul_of_nonneg_left hV hP
    _ = _ := by dsimp [P,S,L,r,q,p,n,weightedWickCost,wickCoordinateCost]; ring

private theorem pow_le_exp_of_le {x a : ℝ} (hx : 0 ≤ x) (ha : x ≤ Real.exp a) (p : ℕ) :
    x^p ≤ Real.exp ((p:ℝ)*a) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx ha p

private theorem soften_linear_growth_coefficient (M k : ℕ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (M*k+2:ℕ) * ((A*Real.exp (B*(k:ℝ)^2)*((1+3*(k:ℝ))*(1+(k:ℝ))*9)^(M*k))*2^(M*k)*
      weightedWickCost M k) ≤
      max 1 (16*A)*Real.exp ((B+30*((M:ℝ)+1)+blockBallMass)*((k+1:ℕ):ℝ)^2) := by
  let N : ℝ := (k+1:ℕ)
  let p := M*k
  let r := 2*p+4*(k+1)+1
  let m : ℝ := M
  let L := (1+(k:ℝ))*(4*N)
  let D := (1+3*(k:ℝ))*(1+(k:ℝ))*9
  have hV : 0 ≤ blockBallMass := by unfold blockBallMass; positivity
  have hM : 0 ≤ m := by dsimp [m]; positivity
  have hN : 1 ≤ N := by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hk : (k:ℝ) ≤ N := by dsimp [N]; push_cast; linarith
  have hNs : N ≤ N^2 := by nlinarith
  have hp : (p:ℝ) ≤ m*N := by dsimp [p,m]; push_cast; gcongr
  have hP1 : (p:ℝ)+1 ≤ (m+1)*N := by nlinarith
  have hR : (r:ℝ) ≤ (2*m+5)*N := by dsimp [r,p,N,m]; push_cast; nlinarith
  have hC1 : Real.exp (B*(k:ℝ)^2) ≤ Real.exp (B*N^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk 2) hB)
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hD : D ≤ Real.exp (13*N) := by
    have h1 := Real.add_one_le_exp (3*(k:ℝ))
    have h2 := Real.add_one_le_exp (k:ℝ)
    have h9 : (9:ℝ) ≤ Real.exp 9 := (by linarith : (9:ℝ) ≤ 9+1).trans (Real.add_one_le_exp 9)
    dsimp [D]
    calc
      _ ≤ (Real.exp (3*(k:ℝ))*Real.exp (k:ℝ))*Real.exp 9 := by
        apply mul_le_mul ?_ h9 (by norm_num) (by positivity)
        exact mul_le_mul (by simpa [add_comm] using h1) (by simpa [add_comm] using h2) (by positivity) (by positivity)
      _ = Real.exp (3*(k:ℝ)+(k:ℝ)+9) := by rw [←Real.exp_add,←Real.exp_add]
      _ ≤ Real.exp (13*N) := Real.exp_le_exp.mpr (by dsimp [N]; push_cast; linarith)
  have hDP : D^p ≤ Real.exp ((13*m)*N^2) := by
    refine (pow_le_exp_of_le hD0 hD p).trans (Real.exp_le_exp.mpr ?_)
    exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq (by ring)
  have h2 : (2:ℝ) ≤ Real.exp 1 := by convert Real.add_one_le_exp 1 using 1 <;> norm_num
  have h2P : (2:ℝ)^p ≤ Real.exp (m*N^2) := by
    refine (pow_le_exp_of_le (by norm_num) h2 p).trans (Real.exp_le_exp.mpr ?_)
    simpa only [mul_one] using hp.trans (mul_le_mul_of_nonneg_left hNs hM)
  have h2R : (2:ℝ)^r ≤ Real.exp ((2*m+5)*N^2) := by
    refine (pow_le_exp_of_le (by norm_num) h2 r).trans (Real.exp_le_exp.mpr ?_)
    simpa only [mul_one] using hR.trans (mul_le_mul_of_nonneg_left hNs (by positivity))
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hL : L ≤ Real.exp (5*N) := by
    have h1 : 1+(k:ℝ) ≤ Real.exp (k:ℝ) := by simpa [add_comm] using Real.add_one_le_exp (k:ℝ)
    have h4 : 4*N ≤ Real.exp (4*N) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (4*N))
    dsimp [L]
    calc
      _ ≤ Real.exp (k:ℝ)*Real.exp (4*N) := mul_le_mul h1 h4 (by positivity) (by positivity)
      _ ≤ Real.exp (5*N) := by rw [←Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hLP : L^(p+1) ≤ Real.exp ((5*m+5)*N^2) := by
    refine (pow_le_exp_of_le hL0 hL (p+1)).trans (Real.exp_le_exp.mpr ?_)
    push_cast
    exact (mul_le_mul_of_nonneg_right hP1 (by positivity)).trans_eq (by ring)
  have hP2 : ((p+2:ℕ):ℝ) ≤ Real.exp ((m+1)*N^2) := by
    calc
      _ ≤ Real.exp ((p:ℝ)+1) := by push_cast; convert Real.add_one_le_exp ((p:ℝ)+1) using 1 <;> ring
      _ ≤ _ := Real.exp_le_exp.mpr (hP1.trans (mul_le_mul_of_nonneg_left hNs (by positivity)))
  have hNe : N ≤ Real.exp (N^2) :=
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp N)).trans (Real.exp_le_exp.mpr hNs)
  have hVe : blockBallMass^(k+1) ≤ Real.exp (blockBallMass*N^2) := by
    refine (pow_le_exp_of_le hV ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _).trans
      (Real.exp_le_exp.mpr ?_)
    change N*blockBallMass ≤ _
    rw [mul_comm N]
    exact mul_le_mul_of_nonneg_left hNs hV
  have hWc : weightedWickCost M k = 2^r*(2*L^(p+1))*(8*N)*blockBallMass^(k+1) := by
    unfold weightedWickCost
    rw [show 2*M*k+4*(k+1)+1=r by dsimp [r,p]; ring]
    rfl
  rw [hWc]
  change ((p+2:ℕ):ℝ)*((A*Real.exp (B*(k:ℝ)^2)*D^p)*2^p*
    (2^r*(2*L^(p+1))*(8*N)*blockBallMass^(k+1))) ≤ _
  calc
    _ = (16*A)*(((p+2:ℕ):ℝ)*Real.exp (B*(k:ℝ)^2)*D^p*2^p*2^r*L^(p+1)*N*blockBallMass^(k+1)) := by ring
    _ ≤ (16*A)*(Real.exp ((m+1)*N^2)*Real.exp (B*N^2)*Real.exp ((13*m)*N^2)*
        Real.exp (m*N^2)*Real.exp ((2*m+5)*N^2)*Real.exp ((5*m+5)*N^2)*Real.exp (N^2)*
        Real.exp (blockBallMass*N^2)) := by gcongr <;> assumption
    _ = (16*A)*Real.exp ((B+(22*m+12)+blockBallMass)*N^2) := by
      repeat rw [←Real.exp_add]
      congr 2 <;> ring
    _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by
      change (B+(22*m+12)+blockBallMass)*N^2 ≤ (B+30*(m+1)+blockBallMass)*N^2
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))) (by positivity) (by positivity)


private theorem cutoffCoefficient_absolute_bound (F : TimeTubeFamily) (k : ℕ) :
    cutoffCoefficient (absoluteRegulator F k) ≤
      (F.amplitude*Real.exp (F.rate*(k:ℝ)^2)*((1+3*(k:ℝ))*(1+(k:ℝ))*9)^(F.order*k))*2^(F.order*k) := by
  have hk : 0≤(k:ℝ) := by positivity
  have h : (2*(1+2*(k:ℝ)))*3*(1+(k:ℝ)) ≤
      ((1+3*(k:ℝ))*(1+(k:ℝ))*9)*2 := by nlinarith
  unfold cutoffCoefficient
  change (F.amplitude*Real.exp (F.rate*(k:ℝ)^2)*(2*(1+2*(k:ℝ)))^(F.order*k)) *
    3^(F.order*k)*(1+(k:ℝ))^(F.order*k) ≤ _
  calc
    _ = (F.amplitude*Real.exp (F.rate*(k:ℝ)^2))*((2*(1+2*(k:ℝ)))*3*(1+(k:ℝ)))^(F.order*k) := by
      simp only [mul_pow]; ring
    _ ≤ (F.amplitude*Real.exp (F.rate*(k:ℝ)^2))*
        (((1+3*(k:ℝ))*(1+(k:ℝ))*9)*2)^(F.order*k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity [F.amplitude_pos])
    _ = _ := by rw [mul_pow]; ring

/-- The continuum distribution and all small independent cutoffs obey
one uniform linear-arity OS growth estimate. -/
theorem absolute_uniform_growth (F : TimeTubeFamily) :
    ∃ (A B : ℝ), 1≤A ∧ 0<B ∧ ∀ k (f : Test (k+1)) s, s∈smallCutoffCube k →
      ‖testedPair (absoluteRegulator F k) f (realVectorCutoff s)‖ ≤
      A*Real.exp (B*((k+1:ℕ):ℝ)^2)*osGrowthNorm ((k+1)*(2*F.order+5)) f := by
  let A := max 1 (16*F.amplitude)
  let B := F.rate+30*((F.order:ℝ)+1)+blockBallMass
  have hV : 0≤blockBallMass := by unfold blockBallMass; positivity
  refine ⟨A,B,le_max_left _ _,by dsimp [B]; positivity [F.rate_nonneg],?_⟩
  intro k f s hs
  let J := weightedWickCost F.order k * osGrowthNorm ((k+1)*(2*F.order+5)) f
  have hJ : 0≤J := by dsimp [J,weightedWickCost,wickCoordinateCost]; positivity [osGrowthNorm_nonneg ((k+1)*(2*F.order+5)) f]
  letI : (volume : Measure Euclidean4).IsAddHaarMeasure := by
    rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).addHaar_eq_volume]
    infer_instance
  letI : (volume : Measure (AbsoluteTuple (k+1))).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  refine (cube_bound_of_weights (absoluteRegulator F k) f hJ
    (fun j hj => by
      change (∫ x, (1+‖x‖)^(2*(F.order*k))*‖iteratedTimeTests (absoluteRegulator F k) f j x‖) ≤ J
      simpa only [Nat.mul_assoc, J] using absolute_iterated_weighted_L1 F k f hj) s hs).trans ?_
  change ((F.order*k+2:ℕ):ℝ)*cutoffCoefficient (absoluteRegulator F k)*J ≤ _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cutoffCoefficient_absolute_bound F k) (by positivity)) hJ).trans ?_
  dsimp [J]
  have hN := mul_le_mul_of_nonneg_right
    (soften_linear_growth_coefficient F.order k F.amplitude F.rate F.amplitude_pos.le F.rate_nonneg)
    (osGrowthNorm_nonneg ((k+1)*(2*F.order+5)) f)
  dsimp [A,B]
  exact (le_of_eq (by ring)).trans hN

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
