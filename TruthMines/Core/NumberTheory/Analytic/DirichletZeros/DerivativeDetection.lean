module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.DetectorPoles
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.PowerSumDetection
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.ZeroBoxes

/-!
# Classical local zero detection by high derivatives

The scale is uniform in the conductor and height. The order of the derivative is in a block
proportional to the scale times the conductor-height logarithm. The classical zero-free
region handles the principal correction at bounded ordinates.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Metric Set
open scoped BigOperators Classical

private theorem target_pole {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {η t : ℝ} (hη : 0<η) (hη' : η≤1/8) {w : ℂ}
    (h0 : 0<w.re) (h1 : w.re<1) (hβ : 1-η≤w.re) (ht : |w.im-t|≤η)
    (hz : LFunction χ w=0) :
    w ∈ dirichletRightDiskZeros χ t ∧
      0 < analyticOrderNatAt (poleFreeLFunction χ) w ∧
      1/3 ≤ ‖(η:ℂ)/(densityEvaluationPoint η t-w)‖ := by
  have hc : poleFreeLFunction χ (dirichletZeroCenter t) ≠ 0 :=
    poleFreeLFunction_ne_zero_of_one_le_re χ (by simp)
  have hw : w ∈ dirichletRightDiskZeros χ t := by
    apply (mem_zerosInClosedDisc (differentiable_poleFreeLFunction χ) hc).mpr
    refine ⟨mem_closedBall_iff_norm.mpr ?_,(poleFree_eq_zero_iff_strip χ h1).mpr hz⟩
    have h := Complex.norm_le_abs_re_add_abs_im (w-dirichletZeroCenter t)
    rw [sub_re,sub_im,dirichletZeroCenter_re,dirichletZeroCenter_im,abs_of_nonpos (by linarith : w.re-2≤0)] at h
    linarith
  refine ⟨hw,?_,?_⟩
  · rw [← dirichletNontrivialZeroOrder_eq_poleFree χ h0 h1]
    exact dirichletNontrivialZeroOrder_pos χ h0 h1 hz
  have hdist : 0 < ‖densityEvaluationPoint η t-w‖ := by
    have h := Complex.re_le_norm (densityEvaluationPoint η t-w)
    rw [sub_re,densityEvaluationPoint_re] at h
    linarith
  have hdist' : ‖densityEvaluationPoint η t-w‖ ≤ 3*η := by
    have h := Complex.norm_le_abs_re_add_abs_im (densityEvaluationPoint η t-w)
    rw [sub_re,sub_im,densityEvaluationPoint_re,densityEvaluationPoint_im,
      abs_of_nonneg (by linarith : 0≤1+η-w.re),abs_sub_comm t w.im] at h
    linarith
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hη.le]
  exact (le_div_iff₀ hdist).mpr (by linarith)

private theorem target_principal_ordinate {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hprincipal : χ=1) {η t : ℝ} (hη : 0<η) (hη' : η≤1/8)
    {c : ℝ} (hc : 0<c) (hcη : η≤c/Real.log 4)
    (hregion : ∀ ρ : ℂ, 0<ρ.re → ρ.re<1 → LFunction χ ρ=0 →
      1-c/Real.log ((N:ℝ)*(|ρ.im|+2))≤ρ.re → χ≠1 ∧ χ.IsQuadratic ∧ ρ.im=0 ∧
      dirichletNontrivialZeroOrder χ ρ=1)
    {w : ℂ} (h0 : 0<w.re) (h1 : w.re<1) (hβ : 1-η≤w.re) (ht : |w.im-t|≤η)
    (hz : LFunction χ w=0) : 1≤|t| := by
  by_contra! ht'
  have hN : N=1 := hχ.symm.trans (eq_one_iff_conductor_eq_one.mp hprincipal)
  have hab : |w.im|≤2 := by
    calc
      _ = |w.im-t+t| := by ring_nf
      _ ≤ |w.im-t|+|t| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hLog : 0<Real.log ((N:ℝ)*(|w.im|+2)) := by
    rw [hN,Nat.cast_one,one_mul]
    exact Real.log_pos (by linarith [abs_nonneg w.im])
  have hLog4 : Real.log ((N:ℝ)*(|w.im|+2))≤Real.log 4 := by
    rw [hN,Nat.cast_one,one_mul]
    exact Real.log_le_log (by linarith [abs_nonneg w.im]) (by linarith)
  have hnear : 1-c/Real.log ((N:ℝ)*(|w.im|+2))≤w.re := by
    have hdiv := div_le_div_of_nonneg_left hc.le hLog hLog4
    linarith
  exact (hregion w h0 h1 hz hnear).1 hprincipal

private theorem exp_small_block {M : ℕ} (hM : 1≤M) :
    Real.exp (-14*(M:ℝ))+3*Real.exp (-20*(M:ℝ)) ≤ Real.exp (-13*(M:ℝ)) := by
  have hMR : (1:ℝ)≤M := by exact_mod_cast hM
  have h1 : Real.exp (-(M:ℝ))≤1/2 := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (M:ℝ)])
  have h7 : Real.exp (-7*(M:ℝ))≤1/6 := by
    rw [show -7*(M:ℝ)=-(7*(M:ℝ)) by ring,Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (7*(M:ℝ))])
  rw [show -14*(M:ℝ)= -13*(M:ℝ)-(M:ℝ) by ring,sub_eq_add_neg,Real.exp_add,
    show -20*(M:ℝ)= -13*(M:ℝ)+(-7*(M:ℝ)) by ring,Real.exp_add]
  nlinarith [Real.exp_pos (-13*(M:ℝ)),
    mul_nonneg (Real.exp_pos (-13*(M:ℝ))).le (sub_nonneg.mpr h1),
    mul_nonneg (Real.exp_pos (-13*(M:ℝ))).le (sub_nonneg.mpr h7)]

/-- If a true nontrivial zero lies in the near-unit real strip and short ordinate window,
some normalized derivative in the block [M,2M] is large. The threshold and scale are
absolute and independent of the conductor, height, and number of zeros. -/
theorem density_derivative_detection :
    ∃ K ε : ℝ, 40≤K ∧ 0<ε ∧ ε≤1/8 ∧
      ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ (η t lg : ℝ) (M : ℕ), 0<η → η≤ε → 1≤η*lg →
        Real.log ((N:ℝ)*(|t|+2))≤lg → K*η*lg≤M →
        (∃ w : ℂ, 0<w.re ∧ w.re<1 ∧ 1-η≤w.re ∧ |w.im-t|≤η ∧ LFunction χ w=0) →
        ∃ k ∈ Finset.Icc M (2*M), Real.exp (-14*(M:ℝ))≤‖densityLogDerivative χ η t k‖ := by
  obtain ⟨C,hC,hSecond⟩ := density_right_poles_second_moment
  obtain ⟨D,hD,hExpand⟩ := density_logDeriv_disk_expansion
  obtain ⟨c,hc,hRegion⟩ := dirichlet_classical_zero_free_region
  let A := Real.exp 40
  have hA : 3≤A := by dsimp [A]; linarith [Real.add_one_le_exp (40:ℝ)]
  let K := max 40 (max (2*C*A^2) D)
  have hK40 : 40≤K := le_max_left _ _
  have hKD : D≤K := (le_max_right _ _).trans (le_max_right _ _)
  have hKC : 2*C*A^2≤K := (le_max_left _ _).trans (le_max_right _ _)
  let ε := min (1/8) (min (Real.exp (-40)/4) (c/Real.log 4))
  have hε : 0<ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε8 : ε≤1/8 := min_le_left _ _
  have hεexp : ε≤Real.exp (-40)/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεzero : ε≤c/Real.log 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨K,ε,hK40,hε,hε8,?_⟩
  intro N _ χ hχ η t lg M hη hηε hηlg hlg hM htarget
  have hη8 := hηε.trans hε8
  have hηexp : 4*η≤Real.exp (-40) := by linarith [hηε.trans hεexp]
  have hlg0 : 0≤lg := by
    by_contra! h
    nlinarith [mul_neg_of_pos_of_neg hη h]
  have hK0 : 0<K := by linarith
  have hM40 : (40:ℝ)≤M := hK40.trans ((le_mul_of_one_le_right hK0.le hηlg).trans_eq (by ring) |>.trans hM)
  have hM1 : 1≤M := by exact_mod_cast (show (1:ℝ)≤M by linarith)
  let s := densityEvaluationPoint η t
  let S := dirichletRightDiskZeros χ t
  let m := analyticOrderNatAt (poleFreeLFunction χ)
  let p := fun w : ℂ => (η:ℂ)/(s-w)
  let B := C*(1+η*lg)
  have hB : 0≤B := by dsimp [B]; positivity
  have hMass : A^2*B≤M := by
    calc
      _ = C*A^2*(1+η*lg) := by dsimp [B]; ring
      _ ≤ C*A^2*(2*(η*lg)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2*C*A^2)*(η*lg) := by ring
      _ ≤ K*(η*lg) := mul_le_mul_of_nonneg_right hKC (by positivity)
      _ ≤ _ := by linarith
  have hBM : B≤M := (le_mul_of_one_le_left hB (by nlinarith)).trans hMass
  have hmoment : (∑ w ∈ S,(m w:ℝ)*‖p w‖^2)≤B := by
    simp only [p,norm_div,Complex.norm_real,Real.norm_of_nonneg hη.le]
    refine (hSecond χ η t hη (by linarith)).trans ?_
    dsimp [B]
    gcongr
  obtain ⟨w,h0,h1,hβ,ht,hz⟩ := htarget
  obtain ⟨hw,hmw,hpw⟩ := target_pole χ hη hη8 h0 h1 hβ ht hz
  obtain ⟨l,hl,hPower⟩ := weighted_power_sum_detection S m p hA hB M hM1 hMass hmoment ⟨w,hw,hmw,hpw⟩
  let k := l-1
  have hk0 : M≤k := by have := (Finset.mem_Icc.mp hl).1; dsimp [k]; omega
  have hk1 : k≤2*M := by have := (Finset.mem_Icc.mp hl).2; dsimp [k]; omega
  have hlk : l=k+1 := by have := (Finset.mem_Icc.mp hl).1; dsimp [k]; omega
  refine ⟨k,Finset.mem_Icc.mpr ⟨hk0,hk1⟩,?_⟩
  let P := ∑ w ∈ S,(m w:ℂ)*(p w)^(k+1)
  let Z := if χ=1 then ((η:ℂ)/(s-1))^(k+1) else 0
  have hFar : B*(1/A)^(M-1)≤Real.exp (-20*(M:ℝ)) := by
    have he : 1/A=Real.exp (-40) := by dsimp [A]; rw [Real.exp_neg,one_div]
    rw [he,← Real.exp_nat_mul,Nat.cast_sub hM1,Nat.cast_one]
    calc
      _ ≤ (M:ℝ)*Real.exp (((M:ℝ)-1)*(-40)) := mul_le_mul_of_nonneg_right hBM (Real.exp_pos _).le
      _ ≤ Real.exp M*Real.exp (((M:ℝ)-1)*(-40)) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (M:ℝ)]) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith
  have hP : Real.exp (-13*(M:ℝ))-Real.exp (-20*(M:ℝ))≤‖P‖ := by
    rw [hlk] at hPower
    exact (sub_le_sub_left hFar _).trans hPower
  have hR : ‖densityLogDerivative χ η t k-P+Z‖≤Real.exp (-20*(M:ℝ)) := by
    have hb := hExpand χ η t hη (by linarith) k
    change ‖densityLogDerivative χ η t k-P+Z‖≤_ at hb
    refine hb.trans ?_
    have hDeta : D*Real.log ((N:ℝ)*(|t|+2))*η≤M := by
      calc
        _ ≤ D*lg*η := by gcongr
        _ = D*(η*lg) := by ring
        _ ≤ K*(η*lg) := mul_le_mul_of_nonneg_right hKD (by positivity)
        _ ≤ _ := by linarith
    calc
      _ ≤ (M:ℝ)*(Real.exp (-40))^k := by gcongr
      _ ≤ Real.exp M*Real.exp ((k:ℝ)*(-40)) := by
        rw [← Real.exp_nat_mul]
        gcongr
        linarith [Real.add_one_le_exp (M:ℝ)]
      _ ≤ _ := by
        rw [← Real.exp_add,Real.exp_le_exp]
        have : (M:ℝ)≤k := by exact_mod_cast hk0
        linarith
  have hZ : ‖Z‖≤Real.exp (-20*(M:ℝ)) := by
    by_cases hprincipal : χ=1
    · have ht1 := target_principal_ordinate hχ hprincipal hη hη8 hc (hηε.trans hεzero)
        (hRegion χ).1 h0 h1 hβ ht hz
      have hnorm : 1≤‖s-1‖ := by
        have h := Complex.abs_im_le_norm (s-1)
        simpa [s] using ht1.trans (by simpa [s] using h)
      simp only [Z,hprincipal,ite_true,norm_pow,norm_div,Complex.norm_real,Real.norm_of_nonneg hη.le]
      calc
        _ ≤ η^(k+1) := pow_le_pow_left₀ (by positivity) (div_le_self hη.le hnorm) _
        _ ≤ (Real.exp (-40))^(k+1) := pow_le_pow_left₀ hη.le (by linarith) _
        _ ≤ _ := by
          rw [← Real.exp_nat_mul,Real.exp_le_exp]
          have : (M:ℝ)≤k := by exact_mod_cast hk0
          push_cast
          linarith
    · simp [Z,hprincipal,le_of_lt (Real.exp_pos _)]
  have htriangle : ‖P‖≤‖densityLogDerivative χ η t k‖+‖Z‖+‖densityLogDerivative χ η t k-P+Z‖ := by
    conv_lhs => rw [show P=densityLogDerivative χ η t k+Z-(densityLogDerivative χ η t k-P+Z) by ring]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hh := exp_small_block hM1
  linarith

/-- The short-window count in the near-unit strip is controlled by the same local second
moment as the power-sum block. No separation of ordinates is needed. -/
theorem density_short_count_bound :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
      (σ T η t : ℝ), 0<η → η≤1/8 → 1-η≤σ →
      dirichletShortZeroCount χ σ T η t ≤
        C*(1+η*Real.log ((N:ℝ)*(|t|+2))) := by
  obtain ⟨C,hC,hSecond⟩ := density_right_poles_second_moment
  refine ⟨9*C,by positivity,?_⟩
  intro N _ χ σ T η t hη hη' hσ
  let S := dirichletRightDiskZeros χ t
  let m := analyticOrderNatAt (poleFreeLFunction χ)
  let p := fun w : ℂ => (η:ℂ)/(densityEvaluationPoint η t-w)
  let U := (dirichletZeroBox χ σ T).filter (fun z => |z.im-t|≤η)
  have hU (z : ℂ) (hz : z ∈ U) : z∈S ∧ 1/3≤‖p z‖ := by
    obtain ⟨hb,ht⟩ := Finset.mem_filter.mp hz
    obtain ⟨h0,h1,hβ,_,hzero⟩ := (mem_dirichletZeroBox χ).mp hb
    obtain ⟨hw,_,hp⟩ := target_pole χ hη hη' h0 h1 (hσ.trans hβ) ht hzero
    exact ⟨hw,hp⟩
  change (∑ z ∈ U,(m z:ℝ))≤_
  calc
    _ ≤ ∑ z ∈ U,9*((m z:ℝ)*‖p z‖^2) := by
      apply Finset.sum_le_sum
      intro z hz
      have hp := (hU z hz).2
      have hp2 : 1≤9*‖p z‖^2 := by nlinarith
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (m z)) (sub_nonneg.mpr hp2)]
    _ ≤ ∑ z ∈ S,9*((m z:ℝ)*‖p z‖^2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (hU z hz).1) (fun _ _ _ => by positivity)
    _ = 9*∑ z ∈ S,(m z:ℝ)*(η/‖densityEvaluationPoint η t-z‖)^2 := by
      simp_rw [← Finset.mul_sum,p,norm_div,Complex.norm_real,Real.norm_of_nonneg hη.le]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hSecond χ η t hη (by linarith)) (by norm_num)).trans_eq (by ring)

end TruthMines.Core.NumberTheory.Analytic
