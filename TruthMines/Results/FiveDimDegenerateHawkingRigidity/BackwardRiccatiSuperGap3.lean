/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiGap3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace BackwardRiccati

/-- A uniform limit which is bounded on the domain gives a common eventual
bound for the approximating family. -/
theorem uniform_eventually_bound {J : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {B : ℝ} (hlim : TendstoUniformlyOn F f atTop J)
    (hB : ∀ s ∈ J, |f s| ≤ B) :
    ∀ᶠ n in atTop, ∀ s ∈ J, |F n s| ≤ B+1 := by
  have h := Metric.tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one
  filter_upwards [h] with n hn
  intro s hs
  have he := hn s hs
  rw [Real.dist_eq,abs_sub_comm] at he
  calc
    |F n s| = |(F n s-f s)+f s| := by congr 1; ring
    _ ≤ |F n s-f s| + |f s| := abs_add_le _ _
    _ ≤ B+1 := by linarith [hB s hs]

/-- Multiplication for real uniform convergence on a domain with bounded
limits. It handles the non-group multiplication without assuming any lower
bound or nonzero frequency. -/
private theorem uniform_mul_of_bounds {J : Set ℝ} {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ s ∈ J, |f s|≤B) (hgB : ∀ s ∈ J, |g s|≤B)
    (hf : TendstoUniformlyOn F f atTop J) (hg : TendstoUniformlyOn G g atTop J) :
    TendstoUniformlyOn (fun n s => F n s*G n s) (fun s => f s*g s) atTop J := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  let δ := ε/(4*(B+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδmul : δ*(4*(B+1))=ε := by dsimp [δ]; field_simp [show B+1≠0 by positivity]
  have hfε := Metric.tendstoUniformlyOn_iff.mp hf δ hδ
  have hgε := Metric.tendstoUniformlyOn_iff.mp hg δ hδ
  filter_upwards [uniform_eventually_bound hf hfB,hfε,hgε] with n hn hfn hgn
  intro s hs
  have he := hfn s hs
  have he' := hgn s hs
  rw [Real.dist_eq,abs_sub_comm] at he he' ⊢
  rw [show F n s*G n s-f s*g s =
    F n s*(G n s-g s)+(F n s-f s)*g s by ring]
  calc
    |F n s*(G n s-g s)+(F n s-f s)*g s|
      ≤ |F n s*(G n s-g s)|+|(F n s-f s)*g s| := abs_add_le _ _
    _ ≤ (B+1)*δ+δ*B := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hn s hs) he'.le (abs_nonneg _) (by positivity))
        (mul_le_mul he.le (hgB s hs) (abs_nonneg _) hδ.le)
    _ < ε := by nlinarith

theorem continuousOn_common_bound {J : Set ℝ} (hJ : IsCompact J) (hJ' : J.Nonempty)
    {f g : ℝ → ℝ} (hf : ContinuousOn f J) (hg : ContinuousOn g J) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ s ∈ J, |f s|≤B)∧(∀ s ∈ J, |g s|≤B) := by
  obtain ⟨x,hx,hxf⟩ := hJ.exists_isMaxOn hJ' hf.abs
  obtain ⟨y,hy,hyg⟩ := hJ.exists_isMaxOn hJ' hg.abs
  exact ⟨|f x|+|g y|,by positivity,
    fun s hs => (hxf hs).trans (le_add_of_nonneg_right (abs_nonneg _)),
    fun s hs => (hyg hs).trans (le_add_of_nonneg_left (abs_nonneg _))⟩

theorem uniform_mul_compact {J : Set ℝ} (hJ : IsCompact J) (hJ' : J.Nonempty)
    {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hfc : ContinuousOn f J) (hgc : ContinuousOn g J)
    (hf : TendstoUniformlyOn F f atTop J) (hg : TendstoUniformlyOn G g atTop J) :
    TendstoUniformlyOn (fun n s => F n s*G n s) (fun s => f s*g s) atTop J := by
  obtain ⟨B,hB,hfB,hgB⟩ := continuousOn_common_bound hJ hJ' hfc hgc
  exact uniform_mul_of_bounds hB hfB hgB hf hg

theorem uniform_constant_seq {J : Set ℝ} {x : ℕ → ℝ} {a : ℝ}
    (h : Tendsto x atTop (𝓝 a)) :
    TendstoUniformlyOn (fun n (_ : ℝ) => x n) (fun _ => a) atTop J := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have he := Metric.tendsto_nhds.mp h ε hε
  exact he.mono fun n hn s hs => by rwa [dist_comm]

theorem uniform_of_fixed {J : Set ℝ} (f : ℝ → ℝ) :
    TendstoUniformlyOn (fun (_ : ℕ) s => f s) f atTop J :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    Eventually.of_forall fun n s hs => by simpa using hε

theorem uniform_contAt_const {J : Set ℝ} {q : ℕ → ℝ → ℝ} {a : ℝ} {f : ℝ → ℝ}
    (hq : TendstoUniformlyOn q (fun _ => a) atTop J) (hf : ContinuousAt f a) :
    TendstoUniformlyOn (fun n s => f (q n s)) (fun _ => f a) atTop J := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hδf⟩ := Metric.continuousAt_iff.mp hf ε hε
  have h := Metric.tendstoUniformlyOn_iff.mp hq δ hδ
  exact h.mono fun n hn s hs => by rw [dist_comm]; exact hδf (by rw [dist_comm]; exact hn s hs)


/-- Two-dimensional directional coefficients of the given smooth model. -/
def modelB (M : DegenerateHorizonModelOpData) (r : ℝ) := ![M.b₁ r,M.b₂ r]

def superRadial (L : ℝ) (n : ℕ) : ℝ := Real.exp (-L)^n

def superScale (ρ : ℝ) (n : ℕ) : ℝ := ρ^n

def superTime (L : ℝ) (n : ℕ) : ℝ := (n:ℝ)*L

def superCenter (M : DegenerateHorizonModelOpData) (L : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  let Ω := omegaPair M.Ω₁ M.Ω₂
  let e := perpendicularPair M.Ω₁ M.Ω₂
  shiftedCenter Ω e (dot2 (modelB M 0) e * superRadial L n)

def superMode (M : DegenerateHorizonModelOpData) (L ρ : ℝ) (n : ℕ) : Fin 2 → ℤ :=
  roundedMode (superScale ρ n) (superCenter M L n)

def superNormed (M : DegenerateHorizonModelOpData) (L ρ : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  normalizedRounded (superScale ρ n) (superCenter M L n)

theorem superRadial_pos (L : ℝ) (n : ℕ) : 0 < superRadial L n := by
  unfold superRadial
  positivity

theorem superRadial_limit {L : ℝ} (hL : 0 < L) :
    Tendsto (superRadial L) atTop (𝓝 0) := by
  unfold superRadial
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hL))

private theorem superInv_scale_limit {ρ : ℝ} (hρ : 1 < ρ) :
    Tendsto (fun n => 1/superScale ρ n) atTop (𝓝 0) := by
  have hpos : 0 < ρ := by linarith
  simpa only [superScale,one_div,inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hpos.le) ((inv_lt_one₀ hpos).2 hρ))

private theorem superInv_phase_limit {L ρ : ℝ} (hρ : Real.exp L < ρ) :
    Tendsto (fun n => 1/(superScale ρ n*superRadial L n)) atTop (𝓝 0) := by
  have hpos : 0 < ρ*Real.exp (-L) := mul_pos ((Real.exp_pos L).trans hρ) (Real.exp_pos _)
  have hgt : 1 < ρ*Real.exp (-L) := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (one_lt_div (Real.exp_pos L)).2 hρ
  simpa only [superScale,superRadial,← mul_pow,one_div,inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hpos.le)
      ((inv_lt_one₀ hpos).2 hgt))

theorem tendsto_by_abs_error {F E : ℕ → ℝ} {a : ℝ}
    (hE : Tendsto E atTop (𝓝 0))
    (h : ∀ n, |F n-a|≤E n) : Tendsto F atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hE.eventually_lt_const hε] with n hn
  rw [Real.dist_eq]
  exact (h n).trans_lt hn

theorem superNormed_limit (M : DegenerateHorizonModelOpData) {L ρ : ℝ}
    (hL : 0 < L) (hρ : Real.exp L < ρ) (i : Fin 2) :
    Tendsto (fun n => superNormed M L ρ n i) atTop
      (𝓝 (perpendicularPair M.Ω₁ M.Ω₂ i)) := by
  let Ω := omegaPair M.Ω₁ M.Ω₂
  let e := perpendicularPair M.Ω₁ M.Ω₂
  let A := dot2 (modelB M 0) e
  have hρ1 : 1 < ρ := (Real.one_lt_exp_iff.mpr hL).trans hρ
  have hn : ∀ n, 0 < superScale ρ n := by intro n; unfold superScale; positivity
  have hcent : Tendsto (fun n => superCenter M L n i) atTop (𝓝 (e i)) := by
    have h := ((superRadial_limit hL).const_mul A).mul_const (Ω i) |>.div_const (dot2 Ω Ω)
    have h' := (tendsto_const_nhds (x := e i) (f := atTop (α := ℕ))).sub h
    simpa [superCenter,shiftedCenter,Ω,e,A] using h'
  have herr : Tendsto (fun n => superNormed M L ρ n i-superCenter M L n i) atTop (𝓝 0) := by
    apply tendsto_by_abs_error (E := fun n => (1/2:ℝ)*(1/superScale ρ n))
    · simpa using (superInv_scale_limit hρ1).const_mul (1/2:ℝ)
    · intro n
      rw [sub_zero,show (1/2:ℝ)*(1/superScale ρ n)=1/(2*superScale ρ n) by ring]
      exact normalizedRounded_error (hn n) _ _
  have he := herr.add hcent
  simpa using he

theorem superPhase_limit (M : DegenerateHorizonModelOpData) {L ρ : ℝ}
    (hL : 0 < L) (hρ : Real.exp L < ρ) :
    Tendsto (fun n => dot2 (omegaPair M.Ω₁ M.Ω₂) (superNormed M L ρ n) /
        superRadial L n) atTop
      (𝓝 (-dot2 (modelB M 0) (perpendicularPair M.Ω₁ M.Ω₂))) := by
  let Ω := omegaPair M.Ω₁ M.Ω₂
  let e := perpendicularPair M.Ω₁ M.Ω₂
  let A := dot2 (modelB M 0) e
  have hρ1 : 1 < ρ := (Real.one_lt_exp_iff.mpr hL).trans hρ
  have hn : ∀ n, 0 < superScale ρ n := by intro n; unfold superScale; positivity
  apply tendsto_by_abs_error
    (E := fun n => ((|Ω 0|+|Ω 1|)/2)*(1/(superScale ρ n*superRadial L n)))
  · simpa using (superInv_phase_limit hρ).const_mul ((|Ω 0|+|Ω 1|)/2)
  · intro n
    have hr := superRadial_pos L n
    have hdot : dot2 Ω (superCenter M L n) = -(A*superRadial L n) :=
      dot_shiftedCenter Ω e _ (omegaPair_pos M.nonzero_Ω).ne'
        (pair_orthogonal M.Ω₁ M.Ω₂)
    change |dot2 Ω (superNormed M L ρ n)/superRadial L n-(-A)| ≤ _
    rw [show dot2 Ω (superNormed M L ρ n)/superRadial L n-(-A)=
      (dot2 Ω (superNormed M L ρ n)-dot2 Ω (superCenter M L n))/superRadial L n by
        rw [hdot]; field_simp [hr.ne'],
      abs_div,abs_of_pos hr]
    have h := (div_le_div_iff_of_pos_right hr).2
      (normalizedRounded_dot_error (hn n) (superCenter M L n) Ω)
    exact h.trans_eq (by ring)

theorem superTime_exp (L : ℝ) (n : ℕ) (s : ℝ) :
    Real.exp (superTime L n+s)=Real.exp s/superRadial L n := by
  rw [superTime,superRadial,← Real.exp_nat_mul,mul_neg,Real.exp_neg,Real.exp_add]
  simp [div_eq_mul_inv,mul_comm]

theorem superTime_exp_neg (L : ℝ) (n : ℕ) (s : ℝ) :
    Real.exp (-(superTime L n+s))=superRadial L n*Real.exp (-s) := by
  rw [neg_add,Real.exp_add,superTime,neg_mul_eq_mul_neg,superRadial,Real.exp_nat_mul]

theorem superRadial_uniform {L l u : ℝ} (hL : 0 < L) (hlu : l ≤ u) :
    TendstoUniformlyOn (fun n s => superRadial L n*Real.exp (-s))
      (fun _ => 0) atTop (Icc l u) := by
  have h := uniform_mul_compact isCompact_Icc (nonempty_Icc.mpr hlu)
    (continuous_const.continuousOn (f := fun _ : ℝ => (0:ℝ)))
    (Real.continuous_exp.comp continuous_id.neg).continuousOn
    (uniform_constant_seq (J := Icc l u) (superRadial_limit hL))
    (uniform_of_fixed (fun s => Real.exp (-s)))
  simpa using h

theorem native_coeff_contAt (M : DegenerateHorizonModelOpData) :
    ContinuousAt (fun r => 1/M.a r) 0 ∧ ContinuousAt M.b₁ 0 ∧
    ContinuousAt M.b₂ 0 ∧ ∀ i j, ContinuousAt (fun r => M.γInv r i j) 0 := by
  have hn : Ioo (-M.r₀) M.r₀ ∈ 𝓝 (0:ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [M.hr₀],M.hr₀⟩
  exact ⟨continuousAt_const.div (M.smooth_a.contDiffAt hn).continuousAt M.a_pos.ne',
    (M.smooth_b₁.contDiffAt hn).continuousAt,
    (M.smooth_b₂.contDiffAt hn).continuousAt,
    fun i j => ((M.smooth_γInv i j).contDiffAt hn).continuousAt⟩

def superBeta (M : DegenerateHorizonModelOpData) : ℝ :=
  dot2 (modelB M 0) (perpendicularPair M.Ω₁ M.Ω₂)/M.a 0

def superQ (M : DegenerateHorizonModelOpData) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2,
    M.γInv 0 i j * perpendicularPair M.Ω₁ M.Ω₂ i * perpendicularPair M.Ω₁ M.Ω₂ j)/M.a 0

theorem superQ_pos (M : DegenerateHorizonModelOpData) : 0 < superQ M := by
  unfold superQ
  apply div_pos _ M.a_pos
  apply M.γInv_pos
  rcases M.nonzero_Ω with h|h
  · exact Or.inr h
  · exact Or.inl (neg_ne_zero.mpr h)

theorem superQ_twist (M : DegenerateHorizonModelOpData) (htwist : 1 < M.twistRatioSq) :
    superQ M < (superBeta M)^2 := by
  have hsym := M.γInv_symm 0 ⟨by linarith [M.hr₀],M.hr₀⟩
  have h10 : M.γInv 0 1 0 = M.γInv 0 0 1 := congr_fun (congr_fun hsym 0) 1
  have hp := superQ_pos M
  have hQ : superQ M = (M.γInv 0 0 0 * M.Ω₂ ^ 2 -
      2*M.γInv 0 0 1*M.Ω₁*M.Ω₂ + M.γInv 0 1 1*M.Ω₁^2)/M.a 0 := by
    simp [superQ,Fin.sum_univ_two,perpendicularPair,h10]
    ring
  have hB : superBeta M = (-M.b₁ 0*M.Ω₂+M.b₂ 0*M.Ω₁)/M.a 0 := by
    simp [superBeta,dot2,modelB,perpendicularPair]
  rw [hQ] at hp
  have hg := (div_pos_iff.mp hp).resolve_right (by intro hh; linarith [hh.2,M.a_pos])
  unfold DegenerateHorizonModelOpData.twistRatioSq at htwist
  have h := (one_lt_div (mul_pos M.a_pos hg.1)).mp htwist
  rw [hB,hQ,div_pow,lt_div_iff₀ (sq_pos_of_pos M.a_pos)]
  have hid : (M.γInv 0 0 0*M.Ω₂^2-2*M.γInv 0 0 1*M.Ω₁*M.Ω₂+
      M.γInv 0 1 1*M.Ω₁^2)/M.a 0*(M.a 0)^2 =
      M.a 0*(M.γInv 0 0 0*M.Ω₂^2-2*M.γInv 0 0 1*M.Ω₁*M.Ω₂+
      M.γInv 0 1 1*M.Ω₁^2) := by field_simp [M.a_pos.ne']
  rwa [hid]

/-- Exact normalized drift in terms of the slow transverse frequency and
the genuinely discrete stationary phase cancellation. -/
theorem superNormalizedDrift_eq (M : DegenerateHorizonModelOpData) (L ρ : ℝ)
    (n : ℕ) (s : ℝ) :
    let m := superMode M L ρ n
    let z := superNormed M L ρ n
    let r := superRadial L n*Real.exp (-s)
    let Ω := omegaPair M.Ω₁ M.Ω₂
    M.cylDrift (m 0) (m 1) (superTime L n+s)/superScale ρ n =
      (Real.exp s*(dot2 Ω z/superRadial L n)+M.b₁ r*z 0+M.b₂ r*z 1)/M.a r := by
  intro m z r Ω
  unfold DegenerateHorizonModelOpData.cylDrift
  rw [superTime_exp,superTime_exp_neg]
  simp only [m,z,Ω,r,superMode,superNormed,normalizedRounded,dot2,omegaPair,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem superNormalizedQuad_eq (M : DegenerateHorizonModelOpData) (L ρ : ℝ)
    (n : ℕ) (s : ℝ) :
    let m := superMode M L ρ n
    let z := superNormed M L ρ n
    let r := superRadial L n*Real.exp (-s)
    M.cylQuad (m 0) (m 1) (superTime L n+s)/(superScale ρ n)^2 =
      (M.γInv r 0 0*z 0*z 0+M.γInv r 0 1*z 0*z 1+
      M.γInv r 1 0*z 1*z 0+M.γInv r 1 1*z 1*z 1)/M.a r := by
  intro m z r
  unfold DegenerateHorizonModelOpData.cylQuad
  rw [superTime_exp_neg]
  simp only [m,z,r,superMode,superNormed,normalizedRounded,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

/-- For every smooth model, convergence of its actual normalized discrete
drifts and angular forms, uniformly over the complete offset interval. -/
theorem superNormalized_uniform (M : DegenerateHorizonModelOpData) {L ρ l u : ℝ}
    (hL : 0 < L) (hρ : Real.exp L < ρ) (hlu : l ≤ u) :
    let m := superMode M L ρ
    let t := superTime L
    TendstoUniformlyOn (fun n s => M.cylDrift (m n 0) (m n 1) (t n+s) /
        superScale ρ n) (fun s => superBeta M*(1-Real.exp s)) atTop (Icc l u) ∧
    TendstoUniformlyOn (fun n s => M.cylQuad (m n 0) (m n 1) (t n+s) /
        (superScale ρ n)^2) (fun _ => superQ M) atTop (Icc l u) := by
  intro m t
  let J := Icc l u
  let r := fun n s => superRadial L n*Real.exp (-s)
  let Ω := omegaPair M.Ω₁ M.Ω₂
  let e := perpendicularPair M.Ω₁ M.Ω₂
  let z := superNormed M L ρ
  let A := dot2 (modelB M 0) e
  have hJ : IsCompact J := isCompact_Icc
  have hJn : J.Nonempty := nonempty_Icc.mpr hlu
  have hR := superRadial_uniform hL hlu
  have hZ (i : Fin 2) : TendstoUniformlyOn (fun n (_ : ℝ) => z n i)
      (fun _ => e i) atTop J := uniform_constant_seq (superNormed_limit M hL hρ i)
  have hA : TendstoUniformlyOn (fun n (_ : ℝ) => dot2 Ω (z n)/superRadial L n)
      (fun _ => -A) atTop J := uniform_constant_seq (superPhase_limit M hL hρ)
  have hI : TendstoUniformlyOn (fun n s => 1/M.a (r n s))
      (fun _ => 1/M.a 0) atTop J := uniform_contAt_const (f := fun r => 1/M.a r) hR (native_coeff_contAt M).1
  have hB₁ : TendstoUniformlyOn (fun n s => M.b₁ (r n s))
      (fun _ => M.b₁ 0) atTop J := uniform_contAt_const hR (native_coeff_contAt M).2.1
  have hB₂ : TendstoUniformlyOn (fun n s => M.b₂ (r n s))
      (fun _ => M.b₂ 0) atTop J := uniform_contAt_const hR (native_coeff_contAt M).2.2.1
  have hG (i j : Fin 2) : TendstoUniformlyOn (fun n s => M.γInv (r n s) i j)
      (fun _ => M.γInv 0 i j) atTop J :=
    uniform_contAt_const hR ((native_coeff_contAt M).2.2.2 i j)
  have hm (i j : Fin 2) :
      TendstoUniformlyOn (fun n s => M.γInv (r n s) i j*z n i*z n j)
      (fun _ => M.γInv 0 i j*e i*e j) atTop J :=
    uniform_mul_compact hJ hJn continuous_const.continuousOn continuous_const.continuousOn
      (uniform_mul_compact hJ hJn continuous_const.continuousOn continuous_const.continuousOn
        (hG i j) (hZ i)) (hZ j)
  constructor
  · have hexp := uniform_mul_compact hJ hJn Real.continuous_exp.continuousOn
      continuous_const.continuousOn (uniform_of_fixed Real.exp) hA
    have h1 := uniform_mul_compact hJ hJn continuous_const.continuousOn
      continuous_const.continuousOn hB₁ (hZ 0)
    have h2 := uniform_mul_compact hJ hJn continuous_const.continuousOn
      continuous_const.continuousOn hB₂ (hZ 1)
    have hsum := (hexp.add h1).add h2
    have hc : ContinuousOn (fun s => Real.exp s*(-A)+M.b₁ 0*e 0+M.b₂ 0*e 1) J :=
      (((Real.continuous_exp.mul continuous_const).add continuous_const).add continuous_const).continuousOn
    have hfinal := uniform_mul_compact hJ hJn hc continuous_const.continuousOn hsum hI
    convert hfinal using 1
    · funext n s
      rw [show m=superMode M L ρ from rfl,show t=superTime L from rfl,
        superNormalizedDrift_eq M L ρ]
      simp [div_eq_mul_inv,r,Ω,z]
    · funext s
      simp [superBeta,A,modelB,dot2,e]
      ring
  · have hsum := (((hm 0 0).add (hm 0 1)).add (hm 1 0)).add (hm 1 1)
    have hc : ContinuousOn (fun _ : ℝ =>
      M.γInv 0 0 0*e 0*e 0+M.γInv 0 0 1*e 0*e 1+
      M.γInv 0 1 0*e 1*e 0+M.γInv 0 1 1*e 1*e 1) J := continuous_const.continuousOn
    have hfinal := uniform_mul_compact hJ hJn hc continuous_const.continuousOn hsum hI
    convert hfinal using 1
    · funext n s
      rw [show m=superMode M L ρ from rfl,show t=superTime L from rfl,superNormalizedQuad_eq]
      simp [div_eq_mul_inv,r,z]
    · funext s
      simp [superQ,Fin.sum_univ_two,e,div_eq_mul_inv]
      ring
      all_goals simp

theorem superMode_native_gap_eventually (M : DegenerateHorizonModelOpData)
    (htwist : 1<M.twistRatioSq) :
    ∃ L ρ h c : ℝ, 0<L ∧ Real.exp L<ρ ∧ 0<h ∧ h<L/4 ∧ 0<c ∧
      ∀ᶠ n in atTop,
        (∀ s ∈ Icc (-L-h) h, (c/2)*superScale ρ n ≤
          nativeGap M (superMode M L ρ n) (superTime L n+s)) ∧
        (∀ s ∈ Icc (-h) h, (c/2)*superScale ρ n ≤
          nativeGap M (superMode M L ρ n) (superTime L n+s)-
          nativeGap M (superMode M L ρ (n+1)) (superTime L n+s)) := by
  obtain ⟨L,ρ,hL,hleft,hρ,hrev⟩ :=
    supercritical_twist_decay_reversal_window (superQ_pos M) (superQ_twist M htwist)
  obtain ⟨h,c,hh,hhL,hc,hpos,hreverse⟩ :=
    supercritical_profile_gap (superQ_pos M) hL hleft hrev
  let J := Icc (-L-h) h
  let m := superMode M L ρ
  let t := superTime L
  let N := superScale ρ
  let K := fun n s => nativeGap M (m n) (t n+s)
  let D := fun n s => M.cylDrift (m n 0) (m n 1) (t n+s)/N n
  let Q := fun n s => M.cylQuad (m n 0) (m n 1) (t n+s)/(N n)^2
  have hρp : 0 < ρ := (Real.exp_pos L).trans hρ
  have hN (n : ℕ) : 0 < N n := by dsimp [N,superScale]; positivity
  have hrec (n : ℕ) : N (n+1)=ρ*N n := by simp [N,superScale,pow_succ,mul_comm]
  have hJ : J.Nonempty := nonempty_Icc.mpr (by linarith)
  have hDq := superNormalized_uniform M hL hρ (l := -L-h) (u := h) (by linarith)
  have hD : TendstoUniformlyOn D (fun s => superBeta M*(1-Real.exp s)) atTop J := hDq.1
  have hQ : TendstoUniformlyOn Q (fun _ => superQ M) atTop J := hDq.2
  have hDcont : ContinuousOn (fun s => superBeta M*(1-Real.exp s)) J :=
    (continuous_const.mul (continuous_const.sub Real.continuous_exp)).continuousOn
  have hDD := uniform_mul_compact isCompact_Icc hJ hDcont hDcont hD hD
  have hR : TendstoUniformlyOn (fun n s => Q n s-(D n s)^2)
      (fun s => superQ M-(superBeta M)^2*(1-Real.exp s)^2) atTop J := by
    convert hQ.sub hDD using 1
    · funext n s
      simp [pow_two]
    · funext s
      simp [pow_two]
      ring
  have hS := (positive_sqrt_uniform_limit hc hpos hR).2
  have hEq (n : ℕ) (s : ℝ) : K n s/N n=Real.sqrt (Q n s-(D n s)^2) := by
    dsimp [K,nativeGap,Q,D]
    rw [div_pow,← sub_div,Real.sqrt_div' _ (sq_nonneg (N n)),
      Real.sqrt_sq (hN n).le]
  have hlimit : TendstoUniformlyOn (fun n s => K n s/N n)
      (fun s => Real.sqrt (superQ M-(superBeta M)^2*(1-Real.exp s)^2)) atTop J := by
    simpa only [hEq] using hS
  refine ⟨L,ρ,h,c,hL,hρ,hh,hhL,hc,?_⟩
  have hgap := actual_mode_gap_of_uniform_limit hL hh hc hρp hN hrec hpos hreverse hlimit
  filter_upwards [hgap] with n hn
  refine ⟨hn.1,fun s hs => ?_⟩
  have ht : t (n+1)+(s-L)=t n+s := by
    simp [t,superTime,Nat.cast_add]
    ring
  have hv := hn.2 s hs
  change (c/2)*N n ≤ nativeGap M (m n) (t n+s)-
    nativeGap M (m (n+1)) (t (n+1)+(s-L)) at hv
  rwa [ht] at hv

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
