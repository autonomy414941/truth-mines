import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualWightmanUniquenessProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWRadialWeightVolumeProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWGrowthCoordinateComparisonProbe

noncomputable section
open Set Filter Complex MeasureTheory Metric
open scoped Topology BigOperators SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open OSWActualTemporalBoundary OSWPointJetsComplex OSWGrowthCoordinateComparison OSWRadialWeightVolume
open BorchersSchwartzProbe

namespace OSWActualWightmanLinearOrder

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

private theorem absolute_iterated_weighted_L1 (k M : ℕ) (f : Test (k+1))
    {j : ℕ} (hj : j ≤ M*k+1) :
    (∫ x,(1+‖x‖)^(2*M*k)*‖ambientIteratedTests (absoluteWickGapChart k) f j x‖) ≤
      weightedWickCost M k * osGrowthNorm ((k+1)*(2*M+5)) f := by
  let n := k+1
  let p := M*k
  let q := 4*n+1
  let r := 2*p+q
  let S := osGrowthNorm (n*(2*M+5)) f
  let G := absoluteWickGapChart k
  let g := ambientIteratedTests G f j
  let L := (1+(k:ℝ))*(4*(n:ℝ))
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  have hL : 1 ≤ L := by dsimp [L]; nlinarith
  have hR : r ≤ n*(2*M+5) := by
    dsimp [r,p,q,n]
    nlinarith
  have hJ : j ≤ n*(2*M+5) := by
    dsimp [n]
    nlinarith
  have hOne (a : ℕ) (ha : a ≤ n*(2*M+5)) : SchwartzMap.seminorm ℂ a 0 g ≤ L^(p+1)*S := by
    have hS := Schwartz_seminorm_from_os_growth ha hJ f
    have h0 := ambientIteratedTests_seminorm_le G f a j 0
    simp only [zero_add] at h0
    refine h0.trans ?_
    have hi : ‖G.lift (fun _=>1)‖^j ≤ (1+(k:ℝ))^j :=
      pow_le_pow_left₀ (norm_nonneg _) ((absolute_constant_gap_lift_norm k).trans (by linarith)) _
    have hv : 0 ≤ (4*(n:ℝ))^j*S := by positivity [osGrowthNorm_nonneg (n*(2*M+5)) f]
    calc
      _ ≤ ((1+(k:ℝ))^j)*((4*(n:ℝ))^j*S) :=
        mul_le_mul hi hS (apply_nonneg _ _) (by positivity)
      _ = L^j*S := by simp only [L,mul_pow]; ring
      _ ≤ L^(p+1)*S := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hj)
        (osGrowthNorm_nonneg _ _)
  let P := (2:ℝ)^r*(2*L^(p+1))*S
  have hP : 0 ≤ P := by dsimp [P]; positivity [osGrowthNorm_nonneg (n*(2*M+5)) f]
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
  rw [show 2*M*k=2*p by dsimp [p]; ring]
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

/-- OS II's R0-prime arity bound, stated in its coordinate Schwartz norm
with one linear order and one exponential-in-arity-square coefficient. -/
def WightmanLinearOrder (W : ScalarFamily) : Prop :=
  ∃ (w : ℕ) (A B : ℝ),0 < w ∧ 0 < A ∧ 0 < B ∧
    ∀ n (f : Test n),‖W n (fun _=>PUnit.unit) f‖ ≤ A*Real.exp (B*(n:ℝ)^2)*osGrowthNorm (n*w) f

theorem Wightman_R0prime_of_absolute_boundary {F W : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) (hW : IsAbsoluteWickBoundary K W) (hPos : PositiveWightman W) :
    WightmanLinearOrder W := by
  obtain ⟨M,A,B,hM,hA,hB,hT⟩ := K.linear_tube_growth
  let A' := max 1 (16*A)
  let B' := B+30*((M:ℝ)+1)+blockBallMass
  have hV : 0 ≤ blockBallMass := by unfold blockBallMass; positivity
  refine ⟨2*M+5,A',B',by omega,?_,by dsimp [B']; positivity,?_⟩
  · dsimp [A']; exact zero_lt_one.trans_le (le_max_left _ _)
  intro n f
  cases n with
  | zero =>
    rw [hPos.normalized]
    simp only [Nat.cast_zero,zero_pow (by decide : 2≠0),mul_zero,Real.exp_zero,mul_one,zero_mul]
    have h0 := osGrowthNorm_ge_weightedDerivative f (le_rfl : 0 ≤ 0) (0:Fin 0→Euclidean4) Fin.elim0
    have h1 : ‖f 0‖ ≤ osGrowthNorm 0 f := by simpa [osWeight,iteratedFDeriv_zero_apply] using h0
    exact h1.trans (le_mul_of_one_le_left (osGrowthNorm_nonneg _ _) (le_max_left _ _))
  | succ k =>
    let l := 𝓝[>] (0:ℝ)
    have hD : Tendsto (fun e : ℝ=>fun _ : Fin k=>e) l (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · exact ((continuous_pi fun _ : Fin k=>continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with e he
        exact fun _=>he
    let J := weightedWickCost M k * osGrowthNorm ((k+1)*(2*M+5)) f
    have hJ : 0 ≤ J := by dsimp [J,weightedWickCost,wickCoordinateCost]; positivity [osGrowthNorm_nonneg ((k+1)*(2*M+5)) f]
    have hF := (hW k f).comp hD
    apply le_of_tendsto hF.norm
    have hE : ∀ᶠ e : ℝ in l,e∈Ioc (0:ℝ) (1/2) := by
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0),
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with e he₁ he₂
      exact ⟨he₁,he₂.le⟩
    filter_upwards [hE] with e he
    change ‖(∫ x,K.eval k (fun i => (e:ℂ)-I*timeGaps x i) (spaceGaps x)*f x)‖ ≤ _
    refine (quantitative_absolute_Wick_common_test K M A B hA hT k f hJ
      (fun j hj=>absolute_iterated_weighted_L1 k M f hj) e he).trans ?_
    dsimp [J]
    have hN := mul_le_mul_of_nonneg_right (soften_linear_growth_coefficient M k A B hA.le hB.le)
      (osGrowthNorm_nonneg ((k+1)*(2*M+5)) f)
    exact (le_of_eq (by ring)).trans hN

#print axioms absolute_iterated_weighted_L1
#print axioms soften_linear_growth_coefficient
#print axioms Wightman_R0prime_of_absolute_boundary
end OSWActualWightmanLinearOrder
