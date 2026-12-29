/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiSuperGap3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace BackwardRiccati

/-- Continuous extension to the real line by nearest-point projection.
On the open interval this agrees with the original function on a whole
neighborhood, so derivatives do not pick up boundary artefacts. -/
private def clampFunction {E : Type*} (a b : ℝ) (hab : a≤b) (f : ℝ → E) (t : ℝ) : E :=
  f (projIcc a b hab t).1

private theorem clamp_eq {E : Type*} {a b : ℝ} {hab : a≤b} (f : ℝ → E)
    (t : ℝ) (ht : t∈Icc a b) : clampFunction a b hab f t = f t := by
  simp [clampFunction,projIcc_of_mem hab ht]

private theorem clamp_cont {E : Type*} [TopologicalSpace E] {a b : ℝ} {hab : a≤b}
    {f : ℝ → E} (h : ContinuousOn f (Icc a b)) :
    Continuous (clampFunction a b hab f) :=
  (continuousOn_iff_continuous_domRestrict.mp h).comp continuous_projIcc

private theorem clamp_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {hab : a≤b} {f : ℝ → E}
    (hf : ∀ t∈Icc a b, ContDiffAt ℝ (⊤ : ℕ∞) f t) :
    ContDiffOn ℝ (⊤ : ℕ∞) (clampFunction a b hab f) (Ioo a b) := by
  intro t ht
  apply (hf t ⟨ht.1.le,ht.2.le⟩).contDiffWithinAt.congr (fun s hs => ?_) (clamp_eq f t ⟨ht.1.le,ht.2.le⟩)
  exact clamp_eq f s ⟨hs.1.le,hs.2.le⟩

private theorem clamp_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ} {hab : a≤b} {f : ℝ → E} {v : E}
    (ht : t∈Ioo a b) (h : HasDerivAt f v t) :
    HasDerivAt (clampFunction a b hab f) v t := by
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact clamp_eq f s ⟨hs.1.le,hs.2.le⟩

/-- A genuine normalized Fourier mode for a real cylinder drift, with the
positive square-root branch, the bounded first-order radial coefficient,
and arbitrary real varying transverse quadratic coefficient. -/
theorem exists_cylindrical_mode
    {a b k A B R : ℝ} (hab : a < b) (hk : 0<k) (hA : 0≤A) (hB : 0≤B) (hR : 0≤R)
    (D Q d : ℝ → ℝ)
    (hD : ∀ t∈Icc a b, ContDiffAt ℝ (⊤ : ℕ∞) D t)
    (hQ : ∀ t∈Icc a b, ContDiffAt ℝ (⊤ : ℕ∞) Q t)
    (hd : ∀ t∈Icc a b, ContDiffAt ℝ (⊤ : ℕ∞) d t)
    (hK : ∀ t∈Icc a b, k≤Real.sqrt (Q t-(D t)^2))
    (hdB : ∀ t∈Icc a b, |d t|≤B)
    (hres : ∀ t∈Icc a b, |deriv D t|+|deriv (fun s => Real.sqrt (Q s-(D s)^2)) t|+
      |d t| * (|D t|+Real.sqrt (Q t-(D t)^2)) ≤ R)
    (hmap : R+B*A+A^2≤2*k*A) (hlip : B+2*A<2*k) (t₀ : ℝ) :
    ∃ f g : ℝ → ℂ,
      Continuous f ∧ Continuous g ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo a b) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g (Ioo a b) ∧
      (∀ t, f t ≠ 0) ∧ f t₀=1 ∧
      (∀ t∈Icc a b, ‖g t-(Complex.I*(D t : ℂ)-(Real.sqrt (Q t-(D t)^2) : ℂ))‖≤A ∧
        |(g t).re+Real.sqrt (Q t-(D t)^2)|≤A) ∧
      (∀ t, HasDerivAt f (f t*g t) t) ∧
      (∀ t∈Ioo a b, HasDerivAt (deriv f) (-(((d t : ℂ)-2*Complex.I*(D t:ℂ))*deriv f t-
        (Q t:ℂ)*f t)) t) ∧
      (∀ t s, ‖f s‖=‖f t‖*Real.exp (∫ x in t..s, (g x).re)) := by
  let K : ℝ → ℝ := fun t => Real.sqrt (Q t-(D t)^2)
  let p : ℝ → ℂ := fun t => Complex.I*(D t:ℂ)-(K t:ℂ)
  let c : ℝ → ℂ := fun t => (d t:ℂ)-2*Complex.I*(D t:ℂ)
  let q : ℝ → ℂ := fun t => -(Q t:ℂ)
  let e : ℝ → ℂ := fun t => (d t:ℂ)
  have hpos (t : ℝ) (ht : t∈Icc a b) : 0<Q t-(D t)^2 := Real.sqrt_pos.mp (hk.trans_le (hK t ht))
  have hKs (t : ℝ) (ht : t∈Icc a b) : ContDiffAt ℝ (⊤ : ℕ∞) K t :=
    ((hQ t ht).sub ((hD t ht).pow 2)).sqrt (hpos t ht).ne'
  have hcpx (F : ℝ → ℝ) (t : ℝ) (hF : ContDiffAt ℝ (⊤ : ℕ∞) F t) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (F x:ℂ)) t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t hF
  have hps (t : ℝ) (ht : t∈Icc a b) : ContDiffAt ℝ (⊤ : ℕ∞) p t :=
    (contDiffAt_const.mul (hcpx D t (hD t ht))).sub (hcpx K t (hKs t ht))
  have hcs (t : ℝ) (ht : t∈Icc a b) : ContDiffAt ℝ (⊤ : ℕ∞) c t :=
    (hcpx d t (hd t ht)).sub (contDiffAt_const.mul (hcpx D t (hD t ht)))
  have hqs (t : ℝ) (ht : t∈Icc a b) : ContDiffAt ℝ (⊤ : ℕ∞) q t := (hcpx Q t (hQ t ht)).neg
  have hes (t : ℝ) (ht : t∈Icc a b) : ContDiffAt ℝ (⊤ : ℕ∞) e t := hcpx d t (hd t ht)
  have hpps (t : ℝ) (ht : t∈Icc a b) : ContDiffAt ℝ (⊤ : ℕ∞) (deriv p) t :=
    (hps t ht).derivWithin (by simp)
  have hclamp (F : ℝ → ℂ) (h : ∀ t∈Icc a b, ContDiffAt ℝ (⊤ : ℕ∞) F t) :
      Continuous (clampFunction a b hab.le F) :=
    clamp_cont fun t ht => (h t ht).continuousAt.continuousWithinAt
  let Kc := clampFunction a b hab.le K
  let pc := clampFunction a b hab.le p
  let ppc := clampFunction a b hab.le (deriv p)
  let cc := clampFunction a b hab.le c
  let qc := clampFunction a b hab.le q
  let ec := clampFunction a b hab.le e
  have hKc : Continuous Kc := clamp_cont fun t ht => (hKs t ht).continuousAt.continuousWithinAt
  have hId (F : ℝ → ℂ) (t : ℝ) (ht : t∈Icc a b) :
      clampFunction a b hab.le F t=F t := clamp_eq F t ht
  have hKId (t : ℝ) (ht : t∈Icc a b) : Kc t=K t := clamp_eq K t ht
  have hder (t : ℝ) (ht : t∈Icc a b) :
      deriv p t=Complex.I*((deriv D t : ℝ) : ℂ)-((deriv K t : ℝ) : ℂ) := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hD t ht).differentiableAt (by simp)).hasDerivAt
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hKs t ht).differentiableAt (by simp)).hasDerivAt
    exact (((h1.const_mul Complex.I).sub h2).deriv)
  have halg (t : ℝ) (ht : t∈Icc a b) : p t^2+c t*p t+q t=(d t:ℂ)*p t := by
    have hs : (K t)^2=Q t-(D t)^2 := Real.sq_sqrt (hpos t ht).le
    have hs' : (K t:ℂ)^2=(Q t:ℂ)-(D t:ℂ)^2 := by exact_mod_cast hs
    dsimp [p,c,q]
    linear_combination hs' - (D t:ℂ)^2*Complex.I_sq
  obtain ⟨f,z,hf,hz,hzs,hfs,hfz,hf0,_,hzB,hfd,hfdd,ham⟩ :=
    exists_exact_mode hab hk hA hB hR hKc (hclamp p hps) (hclamp _ hpps)
      (hclamp c hcs) (hclamp q hqs) (hclamp e hes)
      (clamp_smooth hKs) (clamp_smooth hps) (clamp_smooth hpps)
      (clamp_smooth hcs) (clamp_smooth hqs) (clamp_smooth hes)
      (hp' := fun t ht => by
        change HasDerivAt pc (ppc t) t
        rw [show ppc t=deriv p t from hId _ t ⟨ht.1.le,ht.2.le⟩]
        exact clamp_derivative ht ((hps t ⟨ht.1.le,ht.2.le⟩).differentiableAt (by simp)).hasDerivAt)
      (hlin := fun t ht => by
        have ht' : t∈Icc a b := ⟨ht.1.le,ht.2.le⟩
        change ec t=2*pc t+cc t+((2*Kc t:ℝ):ℂ)
        rw [show ec t=e t from hId _ _ ht',show pc t=p t from hId _ _ ht',
          show cc t=c t from hId _ _ ht',hKId t ht']
        dsimp [e,p,c]
        push_cast
        ring)
      (hre := fun t ht => by
        change (pc t).re= -Kc t
        rw [show pc t=p t from hId _ _ ht,hKId t ht]
        simp [p])
      (hgap := fun t ht => by rw [hKId t ht]; exact hK t ht)
      (hdB := fun t ht => by
        change ‖ec t‖≤B
        rw [show ec t=e t from hId _ _ ht]
        simpa [e] using hdB t ht)
      (hRB := fun t ht => by
        change ‖ppc t+pc t^2+cc t*pc t+qc t‖≤R
        rw [show ppc t=deriv p t from hId _ _ ht,show pc t=p t from hId _ _ ht,
          show cc t=c t from hId _ _ ht,show qc t=q t from hId _ _ ht,
          show deriv p t+p t^2+c t*p t+q t=deriv p t+(p t^2+c t*p t+q t) by ring,
          halg t ht,hder t ht]
        calc
          _ ≤ ‖Complex.I*((deriv D t : ℝ) : ℂ)-((deriv K t : ℝ) : ℂ)‖+‖(d t:ℂ)*p t‖ := norm_add_le _ _
          _ ≤ |deriv D t|+|deriv K t|+|d t| * (|D t|+K t) := by
            have h1 := norm_sub_le (Complex.I*((deriv D t : ℝ) : ℂ)) ((deriv K t : ℝ) : ℂ)
            have h2 := norm_sub_le (Complex.I*(D t:ℂ)) (K t:ℂ)
            simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at h1 h2 ⊢
            rw [abs_of_nonneg (show 0≤K t from Real.sqrt_nonneg _)] at h2
            exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          _ ≤ R := hres t ht)
      hmap hlip t₀
  let g := fun t => pc t+z t
  refine ⟨f,g,hf,(hclamp p hps).add hz,hfs,(clamp_smooth hps).add hzs,hfz,hf0,?_,hfd,?_,ham⟩
  · intro t ht
    change ‖pc t+z t-p t‖≤A ∧ |(pc t+z t).re+K t|≤A
    rw [show pc t+z t-p t=z t by rw [show pc t=p t from hId _ _ ht]; ring]
    exact ⟨(hzB t ht).1,by simpa only [hKId t ht] using (hzB t ht).2⟩
  · intro t ht
    have ht' : t∈Icc a b := ⟨ht.1.le,ht.2.le⟩
    have hh := hfdd t ht
    change HasDerivAt (deriv f) (-(cc t*deriv f t+qc t*f t)) t at hh
    rw [show cc t=c t from hId _ _ ht',show qc t=q t from hId _ _ ht'] at hh
    convert hh using 1
    dsimp [c,q]
    ring

/-- The exact first-order radial coefficient after (r=e^{-t}) for the
original frozen operator's (c₀(r)r∂_r) term. -/
def nativeRadialDrift (M : DegenerateHorizonModelOpData) (t : ℝ) : ℝ :=
  1-M.c₀ (Real.exp (-t))/M.a (Real.exp (-t))

theorem native_cyl_coeff_smooth (M : DegenerateHorizonModelOpData)
    (m : Fin 2 → ℤ) (t : ℝ)
    (hr : Real.exp (-t)∈Ioo (-M.r₀) M.r₀) (ha : M.a (Real.exp (-t))≠0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (M.cylDrift (m 0) (m 1)) t ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (M.cylQuad (m 0) (m 1)) t ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (nativeRadialDrift M) t := by
  let r := fun t : ℝ => Real.exp (-t)
  have hrC : ContDiffAt ℝ (⊤ : ℕ∞) r t := Real.contDiff_exp.contDiffAt.comp t (contDiffAt_id.neg)
  have hn : Ioo (-M.r₀) M.r₀ ∈ 𝓝 (r t) := isOpen_Ioo.mem_nhds hr
  have hA := (M.smooth_a.contDiffAt hn).comp t hrC
  have hb1 := (M.smooth_b₁.contDiffAt hn).comp t hrC
  have hb2 := (M.smooth_b₂.contDiffAt hn).comp t hrC
  have hc0 := (M.smooth_c₀.contDiffAt hn).comp t hrC
  have hg (i j : Fin 2) := (M.smooth_γInv i j |>.contDiffAt hn).comp t hrC
  constructor
  · unfold DegenerateHorizonModelOpData.cylDrift
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x => (Real.exp x*M.Ω₁+M.b₁ (r x))*(m 0:ℝ)) t :=
      ((Real.contDiff_exp.contDiffAt.mul contDiffAt_const).add hb1).mul contDiffAt_const
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x => (Real.exp x*M.Ω₂+M.b₂ (r x))*(m 1:ℝ)) t :=
      ((Real.contDiff_exp.contDiffAt.mul contDiffAt_const).add hb2).mul contDiffAt_const
    exact (h1.add h2).div hA ha
  · constructor
    · unfold DegenerateHorizonModelOpData.cylQuad
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
      have hG (i j : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun x => M.γInv (r x) i j*(m i:ℝ)*(m j:ℝ)) t :=
        ((hg i j).mul contDiffAt_const).mul contDiffAt_const
      exact (((hG 0 0).add (hG 0 1)).add ((hG 1 0).add (hG 1 1))).div hA ha
    · exact contDiffAt_const.sub (hc0.div hA ha)

private theorem derivative_coeffs_contAt (M : DegenerateHorizonModelOpData) :
    ContinuousAt (fun r => deriv M.a r/(M.a r)^2) 0 ∧
    ContinuousAt (deriv fun r => M.b₁ r/M.a r) 0 ∧
    ContinuousAt (deriv fun r => M.b₂ r/M.a r) 0 ∧
    (∀ i j, ContinuousAt (deriv fun r => M.γInv r i j/M.a r) 0) ∧
    ContinuousAt (fun r => M.c₀ r/M.a r) 0 := by
  have hn : Ioo (-M.r₀) M.r₀ ∈ 𝓝 (0:ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [M.hr₀],M.hr₀⟩
  have hA := M.smooth_a.contDiffAt hn
  have hcA := hA.continuousAt
  have hD : ∀ f : ℝ → ℝ, ContDiffAt ℝ (⊤ : ℕ∞) f 0 →
      ContinuousAt (deriv f) 0 := fun _ hf => (hf.derivWithin (m := 0) (by simp)).continuousAt
  exact ⟨(hD _ hA).div (hcA.pow 2) (pow_ne_zero 2 M.a_pos.ne'),
    hD _ ((M.smooth_b₁.contDiffAt hn).div hA M.a_pos.ne'),
    hD _ ((M.smooth_b₂.contDiffAt hn).div hA M.a_pos.ne'),
    fun i j => hD _ (((M.smooth_γInv i j).contDiffAt hn).div hA M.a_pos.ne'),
    (M.smooth_c₀.continuousOn.continuousAt hn).div hcA M.a_pos.ne'⟩

theorem superNative_domain_eventually (M : DegenerateHorizonModelOpData)
    {L l u : ℝ} (hL : 0<L) (hlu : l≤u) :
    ∀ᶠ n in atTop, ∀ s∈Icc l u,
      Real.exp (-(superTime L n+s))∈Ioo (-M.r₀) M.r₀ ∧
      0<M.a (Real.exp (-(superTime L n+s))) := by
  have hR := superRadial_uniform hL hlu
  have hn : Ioo (-M.r₀) M.r₀ ∈ 𝓝 (0:ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [M.hr₀],M.hr₀⟩
  have hc := uniform_contAt_const hR ((M.smooth_a.contDiffAt hn).continuousAt)
  have he := Metric.tendstoUniformlyOn_iff.mp hR M.r₀ M.hr₀
  have ha := Metric.tendstoUniformlyOn_iff.mp hc (M.a 0) M.a_pos
  filter_upwards [he,ha] with n hn ha
  intro s hs
  have h1 := hn s hs
  have h2 := ha s hs
  rw [Real.dist_eq,zero_sub,abs_neg,abs_lt] at h1
  rw [Real.dist_eq,abs_lt] at h2
  rw [superTime_exp_neg]
  exact ⟨h1,by linarith [h2.2]⟩

theorem superNormalizedDriftDeriv_eq (M : DegenerateHorizonModelOpData)
    (L ρ : ℝ) (n : ℕ) (s : ℝ) :
    let m := superMode M L ρ n
    let z := superNormed M L ρ n
    let r := superRadial L n*Real.exp (-s)
    let Ω := omegaPair M.Ω₁ M.Ω₂
    M.cylDriftDeriv (m 0) (m 1) (superTime L n+s)/superScale ρ n =
      Real.exp s*(dot2 Ω z/superRadial L n)/M.a r+
      (deriv M.a r/(M.a r)^2)*superRadial L n*(dot2 Ω z/superRadial L n)-
      r*(deriv (fun x => M.b₁ x/M.a x) r*z 0+
        deriv (fun x => M.b₂ x/M.a x) r*z 1) := by
  intro m z r Ω
  have hr := (superRadial_pos L n).ne'
  unfold DegenerateHorizonModelOpData.cylDriftDeriv
  rw [superTime_exp,superTime_exp_neg]
  simp only [m,z,Ω,r,superMode,superNormed,normalizedRounded,dot2,omegaPair,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp [hr]
  ring

theorem superNormalizedQuadDeriv_eq (M : DegenerateHorizonModelOpData)
    (L ρ : ℝ) (n : ℕ) (s : ℝ) :
    let m := superMode M L ρ n
    let z := superNormed M L ρ n
    let r := superRadial L n*Real.exp (-s)
    M.cylQuadDeriv (m 0) (m 1) (superTime L n+s)/(superScale ρ n)^2 =
      -r*(deriv (fun x => M.γInv x 0 0/M.a x) r*z 0*z 0+
      deriv (fun x => M.γInv x 0 1/M.a x) r*z 0*z 1+
      deriv (fun x => M.γInv x 1 0/M.a x) r*z 1*z 0+
      deriv (fun x => M.γInv x 1 1/M.a x) r*z 1*z 1) := by
  intro m z r
  unfold DegenerateHorizonModelOpData.cylQuadDeriv
  rw [superTime_exp_neg]
  simp only [m,z,r,superMode,superNormed,normalizedRounded,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem superNormalizedDeriv_uniform (M : DegenerateHorizonModelOpData) {L ρ l u : ℝ}
    (hL : 0 < L) (hρ : Real.exp L < ρ) (hlu : l ≤ u) :
    let m := superMode M L ρ
    let t := superTime L
    TendstoUniformlyOn (fun n s => M.cylDriftDeriv (m n 0) (m n 1) (t n+s) /
        superScale ρ n) (fun s => -superBeta M*Real.exp s) atTop (Icc l u) ∧
    TendstoUniformlyOn (fun n s => M.cylQuadDeriv (m n 0) (m n 1) (t n+s) /
        (superScale ρ n)^2) (fun _ => 0) atTop (Icc l u) ∧
    TendstoUniformlyOn (fun n s => nativeRadialDrift M (t n+s))
        (fun _ => 1-M.c₀ 0/M.a 0) atTop (Icc l u) := by
  intro m t
  let J := Icc l u
  let r := fun n s => superRadial L n*Real.exp (-s)
  let Ω := omegaPair M.Ω₁ M.Ω₂
  let e := perpendicularPair M.Ω₁ M.Ω₂
  let z := superNormed M L ρ
  let A := dot2 (modelB M 0) e
  have hJ : IsCompact J := isCompact_Icc
  have hJn : J.Nonempty := nonempty_Icc.mpr hlu
  have hR : TendstoUniformlyOn r (fun _ => 0) atTop J := superRadial_uniform hL hlu
  have hZ (i : Fin 2) : TendstoUniformlyOn (fun n (_ : ℝ) => z n i)
      (fun _ => e i) atTop J := uniform_constant_seq (superNormed_limit M hL hρ i)
  have hA : TendstoUniformlyOn (fun n (_ : ℝ) => dot2 Ω (z n)/superRadial L n)
      (fun _ => -A) atTop J := uniform_constant_seq (superPhase_limit M hL hρ)
  have hI : TendstoUniformlyOn (fun n s => 1/M.a (r n s))
      (fun _ => 1/M.a 0) atTop J :=
    uniform_contAt_const (f := fun r => 1/M.a r) hR (native_coeff_contAt M).1
  have hDa := uniform_contAt_const hR (derivative_coeffs_contAt M).1
  have hDb1 := uniform_contAt_const hR (derivative_coeffs_contAt M).2.1
  have hDb2 := uniform_contAt_const hR (derivative_coeffs_contAt M).2.2.1
  have hDg (i j : Fin 2) := uniform_contAt_const hR ((derivative_coeffs_contAt M).2.2.2.1 i j)
  have hc0 := uniform_contAt_const hR (derivative_coeffs_contAt M).2.2.2.2
  have hm (i j : Fin 2) :
      TendstoUniformlyOn (fun n s => deriv (fun x => M.γInv x i j/M.a x) (r n s)*z n i*z n j)
      (fun _ => deriv (fun x => M.γInv x i j/M.a x) 0*e i*e j) atTop J :=
    uniform_mul_compact hJ hJn continuous_const.continuousOn continuous_const.continuousOn
      (uniform_mul_compact hJ hJn continuous_const.continuousOn continuous_const.continuousOn
        (hDg i j) (hZ i)) (hZ j)
  have hE := uniform_mul_compact hJ hJn Real.continuous_exp.continuousOn
      continuous_const.continuousOn (uniform_of_fixed Real.exp) hA
  have hE' := uniform_mul_compact hJ hJn
    ((Real.continuous_exp.mul continuous_const).continuousOn) continuous_const.continuousOn hE hI
  have hterm1 := uniform_mul_compact hJ hJn continuous_const.continuousOn
    continuous_const.continuousOn (uniform_constant_seq (J := J) (superRadial_limit hL)) hA
  have hterm2 := uniform_mul_compact hJ hJn continuous_const.continuousOn
    (show ContinuousOn (fun _ : ℝ => (0:ℝ)*(-A)) J from continuous_const.continuousOn)
    hDa hterm1
  have hB1 := uniform_mul_compact hJ hJn continuous_const.continuousOn continuous_const.continuousOn
    hDb1 (hZ 0)
  have hB2 := uniform_mul_compact hJ hJn continuous_const.continuousOn continuous_const.continuousOn
    hDb2 (hZ 1)
  have hBc : ContinuousOn (fun _ : ℝ => deriv (fun x => M.b₁ x/M.a x) 0*e 0+
      deriv (fun x => M.b₂ x/M.a x) 0*e 1) J := continuous_const.continuousOn
  have hterm3 := uniform_mul_compact hJ hJn continuous_const.continuousOn hBc hR (hB1.add hB2)
  constructor
  · have hsum := (hE'.add hterm2).sub hterm3
    convert hsum using 1
    · funext n s
      rw [show m=superMode M L ρ from rfl,show t=superTime L from rfl,superNormalizedDriftDeriv_eq]
      simp [div_eq_mul_inv,Ω,z,r]
      ring
    · funext s
      simp [superBeta,A,div_eq_mul_inv]
      ring
  constructor
  · have hsum := (((hm 0 0).add (hm 0 1)).add (hm 1 0)).add (hm 1 1)
    have hGc : ContinuousOn (fun _ : ℝ =>
      deriv (fun x => M.γInv x 0 0/M.a x) 0*e 0*e 0+
      deriv (fun x => M.γInv x 0 1/M.a x) 0*e 0*e 1+
      deriv (fun x => M.γInv x 1 0/M.a x) 0*e 1*e 0+
      deriv (fun x => M.γInv x 1 1/M.a x) 0*e 1*e 1) J := continuous_const.continuousOn
    have hfinal := uniform_mul_compact hJ hJn continuous_const.continuousOn hGc hR.neg hsum
    convert hfinal using 1
    · funext n s
      rw [show m=superMode M L ρ from rfl,show t=superTime L from rfl,superNormalizedQuadDeriv_eq]
      simp [r,z]
    · funext s
      change (0:ℝ)=(-0)*(deriv (fun x => M.γInv x 0 0/M.a x) 0*e 0*e 0+
        deriv (fun x => M.γInv x 0 1/M.a x) 0*e 0*e 1+
        deriv (fun x => M.γInv x 1 0/M.a x) 0*e 1*e 0+
        deriv (fun x => M.γInv x 1 1/M.a x) 0*e 1*e 1)
      simp
  · have hfinal := (uniform_of_fixed (J := J) (fun _ => (1:ℝ))).sub hc0
    convert hfinal using 1
    · funext n s
      rw [show t=superTime L from rfl,nativeRadialDrift,superTime_exp_neg]
      rfl

/-- Polynomial-size derivative and coefficient bounds for the native modes,
uniformly on all late moving intervals. -/
theorem superNative_symbol_bounds (M : DegenerateHorizonModelOpData) {L ρ l u : ℝ}
    (hL : 0<L) (hρ : Real.exp L<ρ) (hlu : l≤u) :
    ∃ B : ℝ, 1≤B ∧ ∀ᶠ n in atTop, ∀ s∈Icc l u,
      let t := superTime L n+s
      let m := superMode M L ρ n
      let N := superScale ρ n
      |M.cylDrift (m 0) (m 1) t|≤B*N ∧
      |M.cylDriftDeriv (m 0) (m 1) t|≤B*N ∧
      |M.cylQuad (m 0) (m 1) t|≤B*N^2 ∧
      |M.cylQuadDeriv (m 0) (m 1) t|≤B*N^2 ∧
      |nativeRadialDrift M t|≤B := by
  let J := Icc l u
  have hc : IsCompact J := isCompact_Icc
  have hn : J.Nonempty := nonempty_Icc.mpr hlu
  have hN (n : ℕ) : 0<superScale ρ n := by
    unfold superScale; positivity [(Real.exp_pos L).trans hρ]
  have h1 := superNormalized_uniform M hL hρ hlu
  have h2 := superNormalizedDeriv_uniform M hL hρ hlu
  obtain ⟨B,hB,hD,hD'⟩ := continuousOn_common_bound hc hn
    ((continuous_const.mul (continuous_const.sub Real.continuous_exp)).continuousOn :
      ContinuousOn (fun s => superBeta M*(1-Real.exp s)) J)
    ((continuous_const.mul Real.continuous_exp).continuousOn :
      ContinuousOn (fun s => -superBeta M*Real.exp s) J)
  let C := B+|superQ M|+|1-M.c₀ 0/M.a 0|+2
  have hC : 1≤C := by dsimp [C]; linarith [abs_nonneg (superQ M),abs_nonneg (1-M.c₀ 0/M.a 0)]
  refine ⟨C,hC,?_⟩
  have hD1 := uniform_eventually_bound h1.1 hD
  have hD2 := uniform_eventually_bound h2.1 hD'
  have hQ1 := uniform_eventually_bound h1.2 (B := |superQ M|) (fun _ _ => le_rfl)
  have hQ2 := uniform_eventually_bound h2.2.1 (B := 0) (fun _ _ => by simp)
  have hd := uniform_eventually_bound h2.2.2 (B := |1-M.c₀ 0/M.a 0|) (fun _ _ => le_rfl)
  filter_upwards [hD1,hD2,hQ1,hQ2,hd] with n hn1 hn2 hn3 hn4 hn5
  intro s hs
  have a := hn1 s hs
  have b := hn2 s hs
  have c := hn3 s hs
  have d := hn4 s hs
  have e := hn5 s hs
  rw [abs_div,abs_of_pos (hN n),div_le_iff₀ (hN n)] at a b
  rw [abs_div,abs_of_pos (pow_pos (hN n) 2),div_le_iff₀ (pow_pos (hN n) 2)] at c d
  exact ⟨a.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg (superQ M),abs_nonneg (1-M.c₀ 0/M.a 0)]) (hN n).le),
    b.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg (superQ M),abs_nonneg (1-M.c₀ 0/M.a 0)]) (hN n).le),
    c.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg (1-M.c₀ 0/M.a 0)]) (sq_nonneg _)),
    d.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg (superQ M),abs_nonneg (1-M.c₀ 0/M.a 0)]) (sq_nonneg _)),
    e.trans (by dsimp [C]; linarith [abs_nonneg (superQ M),abs_nonneg (1-M.c₀ 0/M.a 0)])⟩

/-- Differentiating the positive native characteristic gap uses the actual
angular symbol derivatives. -/
theorem nativeGap_deriv (M : DegenerateHorizonModelOpData) (m : Fin 2 → ℤ) (t : ℝ)
    (hr : Real.exp (-t)∈Ioo (-M.r₀) M.r₀) (ha : M.a (Real.exp (-t))≠0)
    (hk : 0<nativeGap M m t) :
    deriv (nativeGap M m) t =
      (M.cylQuadDeriv (m 0) (m 1) t-2*M.cylDrift (m 0) (m 1) t*
       M.cylDriftDeriv (m 0) (m 1) t)/(2*nativeGap M m t) := by
  obtain ⟨hD,hQ⟩ := M.hasDerivAt_cylDrift_and_cylQuad hr ha (m 0) (m 1)
  have hpos : 0<M.cylQuad (m 0) (m 1) t-(M.cylDrift (m 0) (m 1) t)^2 :=
    Real.sqrt_pos.mp hk
  have h := (Real.hasDerivAt_sqrt hpos.ne').comp t (hQ.sub (hD.pow 2))
  have h' : HasDerivAt (nativeGap M m)
      ((1/(2*nativeGap M m t))*(M.cylQuadDeriv (m 0) (m 1) t-
        2*M.cylDrift (m 0) (m 1) t*M.cylDriftDeriv (m 0) (m 1) t)) t := by
    convert h using 1
    · rfl
    · simp [nativeGap]
  rw [h'.deriv]
  ring

theorem nativeGap_upper (M : DegenerateHorizonModelOpData) (m : Fin 2 → ℤ)
    {t B N : ℝ} (hB : 1≤B) (hN : 0<N)
    (hQ : |M.cylQuad (m 0) (m 1) t|≤B*N^2) :
    nativeGap M m t≤B*N := by
  have h : M.cylQuad (m 0) (m 1) t-M.cylDrift (m 0) (m 1) t^2≤(B*N)^2 := by
    have h1 := (le_abs_self _).trans hQ
    have h2 := mul_nonneg (show 0≤B*(B-1) by nlinarith) (sq_nonneg N)
    nlinarith [sq_nonneg (M.cylDrift (m 0) (m 1) t)]
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity : 0≤B*N))

theorem superNative_residual_bound (M : DegenerateHorizonModelOpData)
    (m : Fin 2 → ℤ) {t B N κ : ℝ} (hB : 1≤B) (hN : 0<N) (hκ : 0<κ)
    (hr : Real.exp (-t)∈Ioo (-M.r₀) M.r₀) (ha : M.a (Real.exp (-t))≠0)
    (hg : κ*N≤nativeGap M m t)
    (hD : |M.cylDrift (m 0) (m 1) t|≤B*N)
    (hD' : |M.cylDriftDeriv (m 0) (m 1) t|≤B*N)
    (hQ : |M.cylQuad (m 0) (m 1) t|≤B*N^2)
    (hQ' : |M.cylQuadDeriv (m 0) (m 1) t|≤B*N^2)
    (hd : |nativeRadialDrift M t|≤B) :
    |deriv (M.cylDrift (m 0) (m 1)) t|+|deriv (nativeGap M m) t|+
      |nativeRadialDrift M t| * (|M.cylDrift (m 0) (m 1) t|+nativeGap M m t) ≤
      (B+(B+2*B^2)/(2*κ)+2*B^2)*N := by
  have hkp : 0<nativeGap M m t := (mul_pos hκ hN).trans_le hg
  have hKup := nativeGap_upper M m hB hN hQ
  have hK' : |deriv (nativeGap M m) t|≤(B+2*B^2)/(2*κ)*N := by
    rw [nativeGap_deriv M m t hr ha hkp,abs_div,abs_of_pos (by positivity : 0<2*nativeGap M m t)]
    have hnum : |M.cylQuadDeriv (m 0) (m 1) t-2*M.cylDrift (m 0) (m 1) t*
        M.cylDriftDeriv (m 0) (m 1) t|≤(B+2*B^2)*N^2 := by
      calc
        _ ≤ |M.cylQuadDeriv (m 0) (m 1) t|+|2*M.cylDrift (m 0) (m 1) t*
          M.cylDriftDeriv (m 0) (m 1) t| := by
          have h := norm_sub_le (M.cylQuadDeriv (m 0) (m 1) t)
            (2*M.cylDrift (m 0) (m 1) t*M.cylDriftDeriv (m 0) (m 1) t)
          simpa only [Real.norm_eq_abs] using h
        _ ≤ B*N^2+2*(B*N)*(B*N) := by
          rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
          gcongr
        _ = _ := by ring
    calc
      _ ≤ ((B+2*B^2)*N^2)/(2*(κ*N)) := by
        exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hg (by norm_num))).trans
          (div_le_div_of_nonneg_right hnum (by positivity))
      _ = _ := by field_simp [hκ.ne',hN.ne']
  have hderD := (M.hasDerivAt_cylDrift_and_cylQuad hr ha (m 0) (m 1)).1.deriv
  rw [hderD]
  have hprod : |nativeRadialDrift M t| *
      (|M.cylDrift (m 0) (m 1) t|+nativeGap M m t)≤2*B^2*N := by
    calc
      _ ≤ B*(B*N+B*N) := by
        exact mul_le_mul hd (add_le_add hD hKup) (by positivity) (by positivity)
      _ = _ := by ring
  linarith [hD',hK',hprod]

/-- Exact nonvanishing mode data for a specified native integer Fourier mode
on one cylinder interval, with no hidden choice of frequencies or potential. -/
structure NativeExactMode (M : DegenerateHorizonModelOpData) (m : Fin 2 → ℤ)
    (a b A : ℝ) where
  f : ℝ → ℂ
  g : ℝ → ℂ
  continuous_f : Continuous f
  continuous_g : Continuous g
  smooth_f : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo a b)
  smooth_g : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioo a b)
  nonzero_f : ∀ t, f t≠0
  root_error : ∀ t∈Icc a b,
    ‖g t-(Complex.I*(M.cylDrift (m 0) (m 1) t:ℂ)-(nativeGap M m t:ℂ))‖≤A
  rate_error : ∀ t∈Icc a b, |(g t).re+nativeGap M m t|≤A
  df : ∀ t, HasDerivAt f (f t*g t) t
  ode : ∀ t∈Ioo a b, HasDerivAt (deriv f) (-(((nativeRadialDrift M t:ℂ)-
    2*Complex.I*(M.cylDrift (m 0) (m 1) t:ℂ))*deriv f t-
      (M.cylQuad (m 0) (m 1) t:ℂ)*f t)) t
  amplitude : ∀ t s, ‖f s‖=‖f t‖*Real.exp (∫ x in t..s, (g x).re)

theorem exists_native_exact_mode (M : DegenerateHorizonModelOpData) (m : Fin 2 → ℤ)
    {a b k A B R : ℝ} (hab : a<b) (hk : 0<k) (hA : 0≤A) (hB : 0≤B) (hR : 0≤R)
    (hdom : ∀ t∈Icc a b, Real.exp (-t)∈Ioo (-M.r₀) M.r₀ ∧ 0<M.a (Real.exp (-t)))
    (hg : ∀ t∈Icc a b, k≤nativeGap M m t)
    (hd : ∀ t∈Icc a b, |nativeRadialDrift M t|≤B)
    (hres : ∀ t∈Icc a b,
      |deriv (M.cylDrift (m 0) (m 1)) t|+|deriv (nativeGap M m) t|+
      |nativeRadialDrift M t| * (|M.cylDrift (m 0) (m 1) t|+nativeGap M m t)≤R)
    (hmap : R+B*A+A^2≤2*k*A) (hlip : B+2*A<2*k) :
    Nonempty (NativeExactMode M m a b A) := by
  have hs (t : ℝ) (ht : t∈Icc a b) := native_cyl_coeff_smooth M m t
    (hdom t ht).1 (hdom t ht).2.ne'
  obtain ⟨f,g,hf,hg',hfs,hgs,hfz,_,herr,hdf,hode,hamp⟩ :=
    exists_cylindrical_mode hab hk hA hB hR (M.cylDrift (m 0) (m 1)) (M.cylQuad (m 0) (m 1))
      (nativeRadialDrift M) (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2.1)
      (fun t ht => (hs t ht).2.2) hg hd hres hmap hlip a
  exact ⟨⟨f,g,hf,hg',hfs,hgs,hfz,fun t ht => (herr t ht).1,
    fun t ht => (herr t ht).2,hdf,hode,hamp⟩⟩

/-- Late actual supercritical modes exist on their full moving intervals,
with bounded logarithmic correction, domination and a common positive
decay-rate reversal. -/
theorem superNative_exact_modes_eventually (M : DegenerateHorizonModelOpData)
    (htwist : 1<M.twistRatioSq) :
    ∃ L ρ h κ A : ℝ, 0<L ∧ Real.exp L<ρ ∧ 0<h ∧ h<L/4 ∧ 0<κ ∧ 0<A ∧
      ∀ᶠ n in atTop,
        Nonempty (NativeExactMode M (superMode M L ρ n)
          (superTime L n-L-h) (superTime L n+h) A) ∧
        (∀ s∈Icc (-L-h) h, κ*superScale ρ n≤
          nativeGap M (superMode M L ρ n) (superTime L n+s)) ∧
        (∀ s∈Icc (-h) h, κ*superScale ρ n≤
          nativeGap M (superMode M L ρ n) (superTime L n+s)-
          nativeGap M (superMode M L ρ (n+1)) (superTime L n+s)) := by
  obtain ⟨L,ρ,h,c,hL,hρ,hh,hhL,hc,hgaps⟩ := superMode_native_gap_eventually M htwist
  let κ := c/2
  have hκ : 0<κ := by dsimp [κ]; positivity
  obtain ⟨B,hB,hbounds⟩ := superNative_symbol_bounds M hL hρ (l := -L-h) (u := h) (by linarith)
  have hdom := superNative_domain_eventually M hL (l := -L-h) (u := h) (by linarith)
  let R0 := B+(B+2*B^2)/(2*κ)+2*B^2
  have hR0 : 0≤R0 := by dsimp [R0]; positivity
  let A := (R0+1)/κ
  have hA : 0<A := by dsimp [A]; positivity
  have hAN : κ*A=R0+1 := by dsimp [A]; field_simp [hκ.ne']
  have hρ1 : 1<ρ := (Real.one_lt_exp_iff.mpr hL).trans hρ
  have hlarge : Tendsto (superScale ρ) atTop atTop := by
    exact tendsto_pow_atTop_atTop_of_one_lt hρ1
  have hmap := hlarge.eventually_ge_atTop (B*A+A^2)
  have hlip := hlarge.eventually_gt_atTop ((B+2*A)/(2*κ))
  refine ⟨L,ρ,h,κ,A,hL,hρ,hh,hhL,hκ,hA,?_⟩
  filter_upwards [hgaps,hbounds,hdom,hmap,hlip] with n hn hbounds hdom hmap hlip
  let N := superScale ρ n
  have hN : 0<N := by dsimp [N,superScale]; positivity
  let t₀ := superTime L n
  let a := t₀-L-h
  let b := t₀+h
  let m := superMode M L ρ n
  have hconv (t : ℝ) (ht : t∈Icc a b) : t-t₀∈Icc (-L-h) h ∧ t=t₀+(t-t₀) := by
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,by ring⟩
  refine ⟨?_,hn.1,hn.2⟩
  apply exists_native_exact_mode M m (k := κ*N) (B := B) (R := R0*N)
    (by linarith) (mul_pos hκ hN) hA.le (by linarith) (mul_nonneg hR0 hN.le)
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]
    exact hdom _ hs
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]
    exact hn.1 _ hs
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]
    exact (hbounds _ hs).2.2.2.2
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]
    have hb := hbounds _ hs
    exact superNative_residual_bound M m hB hN hκ (hdom _ hs).1 (hdom _ hs).2.ne'
      (hn.1 _ hs) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
  · change B*A+A^2≤N at hmap
    calc
      R0*N+B*A+A^2≤(R0+1)*N := by linarith
      _ = κ*A*N := by rw [hAN]
      _ ≤ 2*(κ*N)*A := by nlinarith [mul_nonneg (mul_nonneg hκ.le hN.le) hA.le]
  · exact (div_lt_iff₀ (by positivity : 0<2*κ)).mp hlip |>.trans_eq (by ring)

/-- Rounded modes in the critical example, normalized by their genuine
angular-frequency scale. -/
def criticalNormed (Ω₁ Ω₂ : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  normalizedRounded (criticalFrequency n)
    (shiftedCenter (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂)
      ((33/8:ℝ)*(criticalRadialScale n)^2))

theorem criticalRadial_limit : Tendsto criticalRadialScale atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)

theorem criticalNormed_limit (Ω₁ Ω₂ : ℝ) (i : Fin 2) :
    Tendsto (fun n => criticalNormed Ω₁ Ω₂ n i) atTop
      (𝓝 (perpendicularPair Ω₁ Ω₂ i)) := by
  let Ω := omegaPair Ω₁ Ω₂
  let e := perpendicularPair Ω₁ Ω₂
  let v := fun n => shiftedCenter Ω e ((33/8:ℝ)*(criticalRadialScale n)^2)
  have hN (n : ℕ) : 0<criticalFrequency n := by unfold criticalFrequency; positivity [(criticalRadialScale_mem n).1]
  have hv : Tendsto (fun n => v n i) atTop (𝓝 (e i)) := by
    have h := ((criticalRadial_limit.pow 2).const_mul (33/8:ℝ)).mul_const (Ω i)
      |>.div_const (dot2 Ω Ω)
    have h' := (tendsto_const_nhds (x := e i) (f := atTop (α := ℕ))).sub h
    simpa [v,shiftedCenter] using h'
  have herr : Tendsto (fun n => criticalNormed Ω₁ Ω₂ n i-v n i) atTop (𝓝 0) := by
    apply tendsto_by_abs_error (E := fun n => (criticalRadialScale n)^3/2)
    · simpa using (criticalRadial_limit.pow 3).div_const (2:ℝ)
    · intro n
      have hid : (criticalRadialScale n)^3/2=1/(2*criticalFrequency n) := by
        unfold criticalFrequency
        field_simp [(criticalRadialScale_mem n).1.ne']
      rw [sub_zero,hid]
      exact normalizedRounded_error (hN n) _ _
  simpa using herr.add hv

theorem criticalPhase_limit (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁≠0 ∨ Ω₂≠0) :
    Tendsto (fun n => dot2 (omegaPair Ω₁ Ω₂) (criticalNormed Ω₁ Ω₂ n)/
      (criticalRadialScale n)^2) atTop (𝓝 (-(33/8:ℝ))) := by
  let Ω := omegaPair Ω₁ Ω₂
  let e := perpendicularPair Ω₁ Ω₂
  let v := fun n => shiftedCenter Ω e ((33/8:ℝ)*(criticalRadialScale n)^2)
  have hN (n : ℕ) : 0<criticalFrequency n := by unfold criticalFrequency; positivity [(criticalRadialScale_mem n).1]
  apply tendsto_by_abs_error (E := fun n => ((|Ω 0|+|Ω 1|)/2)*criticalRadialScale n)
  · simpa using criticalRadial_limit.const_mul ((|Ω 0|+|Ω 1|)/2)
  · intro n
    have hr := (criticalRadialScale_mem n).1
    have heq : dot2 Ω (v n)= -((33/8:ℝ)*(criticalRadialScale n)^2) :=
      dot_shiftedCenter Ω e _ (omegaPair_pos hΩ).ne' (pair_orthogonal Ω₁ Ω₂)
    change |dot2 Ω (criticalNormed Ω₁ Ω₂ n)/(criticalRadialScale n)^2-(-(33/8:ℝ))|≤_
    rw [show dot2 Ω (criticalNormed Ω₁ Ω₂ n)/(criticalRadialScale n)^2-(-(33/8:ℝ))=
      (dot2 Ω (criticalNormed Ω₁ Ω₂ n)-dot2 Ω (v n))/(criticalRadialScale n)^2 by
        rw [heq]; field_simp [hr.ne'],
      abs_div,abs_of_pos (sq_pos_of_pos hr)]
    have hb := (div_le_div_iff_of_pos_right (sq_pos_of_pos hr)).2
      (normalizedRounded_dot_error (hN n) (v n) Ω)
    exact hb.trans_eq (by unfold criticalFrequency; field_simp [hr.ne'])

theorem criticalTime_eq_super (n : ℕ) : criticalTime n=superTime (Real.log 2) n := by
  induction n with
  | zero => simp [criticalTime,criticalRadialScale,superTime]
  | succ n ih => rw [criticalTime_succ,ih]; simp [superTime,Nat.cast_add,add_mul]

theorem criticalModel_native_domain_eventually (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁≠0 ∨ Ω₂≠0)
    {l u : ℝ} (hlu : l≤u) :
    let M := criticalModel3 Ω₁ Ω₂ hΩ
    ∀ᶠ n in atTop, ∀ s∈Icc l u,
      Real.exp (-(criticalTime n+s))∈Ioo (-M.r₀) M.r₀ ∧
      0<M.a (Real.exp (-(criticalTime n+s))) := by
  intro M
  simpa only [criticalTime_eq_super] using
    superNative_domain_eventually M (Real.log_pos (by norm_num : (1:ℝ)<2)) hlu

private theorem affine_critical_b_deriv (C E : ℝ) (r : ℝ) :
    deriv (fun x => ((1+x)/C)*E) r=E/C := by
  simp [div_eq_mul_inv,mul_comm]

theorem criticalModel3_native_deriv_eq (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁≠0 ∨ Ω₂≠0) (n : ℕ) (s : ℝ) :
    let M := criticalModel3 Ω₁ Ω₂ hΩ
    let m := criticalMode Ω₁ Ω₂ n
    let z := criticalNormed Ω₁ Ω₂ n
    let r := criticalRadialScale n
    let Ω := omegaPair Ω₁ Ω₂
    let e := perpendicularPair Ω₁ Ω₂
    M.cylDriftDeriv (m 0) (m 1) (criticalTime n+s)/(criticalFrequency n*r)=
      Real.exp s*(dot2 Ω z/r^2)-Real.exp (-s)*(dot2 e z/dot2 e e) := by
  intro M m z r Ω e
  have hr := (criticalRadialScale_mem n).1
  have hDen : dot2 e e=Ω₁^2+Ω₂^2 := by
    simp [e,dot2,perpendicularPair]; ring
  unfold DegenerateHorizonModelOpData.cylDriftDeriv
  rw [criticalTime_exp,criticalTime_exp_neg,hDen]
  simp only [M,criticalModel3,m,z,r,Ω,e,criticalMode,criticalNormed,normalizedRounded,
    dot2,omegaPair,perpendicularPair,Matrix.cons_val_zero,Matrix.cons_val_one,
    div_one,one_pow,deriv_const,add_zero,affine_critical_b_deriv]
  field_simp [hr.ne']
  ring

theorem criticalModel3_native_quad_deriv_zero (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁≠0 ∨ Ω₂≠0)
    (n : ℕ) (s : ℝ) :
    let M := criticalModel3 Ω₁ Ω₂ hΩ
    let m := criticalMode Ω₁ Ω₂ n
    M.cylQuadDeriv (m 0) (m 1) (criticalTime n+s)=0 := by
  simp [DegenerateHorizonModelOpData.cylQuadDeriv,criticalModel3]

theorem criticalRadial_eq_super (n : ℕ) : criticalRadialScale n=superRadial (Real.log 2) n := by
  simp [criticalRadialScale,superRadial,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]

theorem critNormalizedDrift_phase (Ω e : Fin 2 → ℝ) (r s : ℝ) (hr : 0<r) :
    let w := normalizedRounded (1/r^3) (shiftedCenter Ω e ((33/8:ℝ)*r^2))
    critNormalizedDrift Ω e r s =
      Real.exp s*(dot2 Ω w/r^2)*r+(1+r*Real.exp (-s))*(dot2 e w/dot2 e e) := by
  intro w
  change dot2 (fun i => Real.exp s/r*Ω i+((1+r*Real.exp (-s))/dot2 e e)*e i) w = _
  unfold dot2
  field_simp [hr.ne']
  ring

theorem criticalNative_symbol_bounds (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁≠0 ∨ Ω₂≠0)
    {l u : ℝ} (hlu : l≤u) :
    let M := criticalModel3 Ω₁ Ω₂ hΩ
    ∃ B : ℝ, 1≤B ∧ ∀ᶠ n in atTop, ∀ s∈Icc l u,
      let t := criticalTime n+s
      let m := criticalMode Ω₁ Ω₂ n
      let N := criticalFrequency n
      let r := criticalRadialScale n
      |M.cylDrift (m 0) (m 1) t|≤B*N ∧
      |M.cylDriftDeriv (m 0) (m 1) t|≤B*N*r ∧
      |M.cylQuad (m 0) (m 1) t|≤B*N^2 ∧
      M.cylQuadDeriv (m 0) (m 1) t=0 ∧
      |nativeRadialDrift M t|≤B := by
  intro M
  let J := Icc l u
  let r := criticalRadialScale
  let N := criticalFrequency
  let Ω := omegaPair Ω₁ Ω₂
  let e := perpendicularPair Ω₁ Ω₂
  let z := criticalNormed Ω₁ Ω₂
  let m := criticalMode Ω₁ Ω₂
  have hJ : IsCompact J := isCompact_Icc
  have hJn : J.Nonempty := nonempty_Icc.mpr hlu
  have he : 0<dot2 e e := perpendicularPair_pos hΩ
  have hr (n : ℕ) : 0<r n := (criticalRadialScale_mem n).1
  have hN (n : ℕ) : 0<N n := by unfold N criticalFrequency; positivity [hr n]
  have hR : TendstoUniformlyOn (fun n s => r n*Real.exp (-s)) (fun _ => 0) atTop J := by
    simpa only [r,criticalRadial_eq_super] using
      superRadial_uniform (Real.log_pos (by norm_num : (1:ℝ)<2)) hlu
  have hZ (i : Fin 2) := criticalNormed_limit Ω₁ Ω₂ i
  have hdotE : Tendsto (fun n => dot2 e (z n)/dot2 e e) atTop (𝓝 1) := by
    have h := (((hZ 0).const_mul (e 0)).add ((hZ 1).const_mul (e 1))).div_const (dot2 e e)
    change Tendsto (fun n => dot2 e (z n)/dot2 e e) atTop (𝓝 (dot2 e e/dot2 e e)) at h
    rw [div_self he.ne'] at h
    exact h
  have hdotZ : Tendsto (fun n => dot2 (z n) (z n)/dot2 e e) atTop (𝓝 1) := by
    have h := (((hZ 0).mul (hZ 0)).add ((hZ 1).mul (hZ 1))).div_const (dot2 e e)
    change Tendsto (fun n => dot2 (z n) (z n)/dot2 e e) atTop (𝓝 (dot2 e e/dot2 e e)) at h
    rw [div_self he.ne'] at h
    exact h
  have hE := uniform_mul_compact hJ hJn Real.continuous_exp.continuousOn
    continuous_const.continuousOn (uniform_of_fixed Real.exp)
    (uniform_constant_seq (J := J) (criticalPhase_limit Ω₁ Ω₂ hΩ))
  have hE' := uniform_mul_compact hJ hJn
    (show ContinuousOn (fun s => Real.exp s*(-(33/8:ℝ))) J from
      (Real.continuous_exp.mul continuous_const).continuousOn)
    continuous_const.continuousOn hE (uniform_constant_seq (J := J) criticalRadial_limit)
  have hB := uniform_mul_compact hJ hJn
    (show ContinuousOn (fun _ : ℝ => (1:ℝ)+0) J from continuous_const.continuousOn)
    continuous_const.continuousOn ((uniform_of_fixed (J := J) (fun _ => (1:ℝ))).add hR)
    (uniform_constant_seq (J := J) hdotE)
  have hD : TendstoUniformlyOn (fun n s => M.cylDrift (m n 0) (m n 1) (criticalTime n+s)/N n)
      (fun _ => 1) atTop J := by
    have h := hE'.add hB
    convert h using 1
    · funext n s
      rw [show M=criticalModel3 Ω₁ Ω₂ hΩ from rfl,show m=criticalMode Ω₁ Ω₂ from rfl,
        show N=criticalFrequency from rfl,criticalModel3_normalized_drift,critNormalizedDrift_phase
          _ _ _ _ (hr n)]
      rfl
    · funext s
      simp
  have hQ : TendstoUniformlyOn (fun n s => M.cylQuad (m n 0) (m n 1) (criticalTime n+s)/(N n)^2)
      (fun _ => 1) atTop J := by
    have h := uniform_constant_seq (J := J) hdotZ
    convert h using 1
    · funext n s
      rw [show M=criticalModel3 Ω₁ Ω₂ hΩ from rfl,show m=criticalMode Ω₁ Ω₂ from rfl,
        show N=criticalFrequency from rfl,criticalModel3_normalized_quad]
      rfl
  have hE2 := uniform_mul_compact hJ hJn
    (Real.continuous_exp.comp continuous_id.neg).continuousOn continuous_const.continuousOn
    (uniform_of_fixed (fun s => Real.exp (-s))) (uniform_constant_seq (J := J) hdotE)
  have hD' : TendstoUniformlyOn (fun n s => M.cylDriftDeriv (m n 0) (m n 1)
      (criticalTime n+s)/(N n*r n))
      (fun s => -(33/8:ℝ)*Real.exp s-Real.exp (-s)) atTop J := by
    convert hE.sub hE2 using 1
    · funext n s
      exact criticalModel3_native_deriv_eq Ω₁ Ω₂ hΩ n s
    · funext s
      simp
      ring
  have hd : TendstoUniformlyOn (fun n s => nativeRadialDrift M (criticalTime n+s))
      (fun _ => 0) atTop J := by
    have heq : (fun n s => nativeRadialDrift M (criticalTime n+s))=(fun (_ : ℕ) (_ : ℝ) => 0) := by
      funext n s
      simp [nativeRadialDrift,M,criticalModel3]
    rw [heq]
    exact uniform_of_fixed _
  obtain ⟨B,hB,hBD',_⟩ := continuousOn_common_bound hJ hJn
    ((continuous_const.mul Real.continuous_exp).sub
      (Real.continuous_exp.comp continuous_id.neg)).continuousOn
    (continuous_const.continuousOn (f := fun _ : ℝ => (1:ℝ)))
  let C := B+2
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  have h1 := uniform_eventually_bound hD (B := 1) (fun _ _ => by simp)
  have h2 := uniform_eventually_bound hD' hBD'
  have h3 := uniform_eventually_bound hQ (B := 1) (fun _ _ => by simp)
  have h4 := uniform_eventually_bound hd (B := 0) (fun _ _ => by simp)
  filter_upwards [h1,h2,h3,h4] with n hn1 hn2 hn3 hn4
  intro s hs
  have a := hn1 s hs
  have b := hn2 s hs
  have c := hn3 s hs
  have d := hn4 s hs
  rw [abs_div,abs_of_pos (hN n),div_le_iff₀ (hN n)] at a
  rw [abs_div,abs_of_pos (mul_pos (hN n) (hr n)),div_le_iff₀ (mul_pos (hN n) (hr n))] at b
  rw [abs_div,abs_of_pos (pow_pos (hN n) 2),div_le_iff₀ (pow_pos (hN n) 2)] at c
  refine ⟨a.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (hN n).le),
    b.trans ?_, c.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _)),
    criticalModel3_native_quad_deriv_zero Ω₁ Ω₂ hΩ n s, d.trans (by dsimp [C]; linarith)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (mul_pos (hN n) (hr n)).le

/-- At the critical ratio, the small derivative of the true drift
compensates the degenerating characteristic discriminant. -/
theorem criticalNative_residual_bound (M : DegenerateHorizonModelOpData)
    (m : Fin 2 → ℤ) {t B N r κ : ℝ} (hB : 1≤B) (hN : 0<N) (hr : 0<r) (hr1 : r≤1) (hκ : 0<κ)
    (hdom : Real.exp (-t)∈Ioo (-M.r₀) M.r₀) (ha : M.a (Real.exp (-t))≠0)
    (hg : κ*N*Real.sqrt r≤nativeGap M m t)
    (hD : |M.cylDrift (m 0) (m 1) t|≤B*N)
    (hD' : |M.cylDriftDeriv (m 0) (m 1) t|≤B*N*r)
    (hQ : |M.cylQuad (m 0) (m 1) t|≤B*N^2)
    (hQ' : M.cylQuadDeriv (m 0) (m 1) t=0)
    (hd : |nativeRadialDrift M t|≤B) :
    |deriv (M.cylDrift (m 0) (m 1)) t|+|deriv (nativeGap M m) t|+
      |nativeRadialDrift M t| * (|M.cylDrift (m 0) (m 1) t|+nativeGap M m t)≤
      (B+B^2/κ+2*B^2)*N := by
  have hx := Real.sqrt_pos.mpr hr
  have hx1 : Real.sqrt r≤1 := by simpa using Real.sqrt_le_sqrt hr1
  have hkp := (mul_pos (mul_pos hκ hN) hx).trans_le hg
  have hKup := nativeGap_upper M m hB hN hQ
  have hK' : |deriv (nativeGap M m) t|≤B^2/κ*N := by
    rw [nativeGap_deriv M m t hdom ha hkp,hQ',zero_sub,abs_div,abs_neg,
      abs_of_pos (by positivity : 0<2*nativeGap M m t)]
    have hnum : |2*M.cylDrift (m 0) (m 1) t*M.cylDriftDeriv (m 0) (m 1) t|
        ≤ 2*(B*N)*(B*N*r) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      gcongr
    calc
      _ ≤ (2*(B*N)*(B*N*r))/(2*(κ*N*Real.sqrt r)) :=
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hg (by norm_num))).trans
          (div_le_div_of_nonneg_right hnum (by positivity))
      _ = B^2/κ*N*Real.sqrt r := by
        field_simp [hκ.ne',hN.ne',hx.ne']
        nlinarith [Real.sq_sqrt hr.le]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hx1
  have hderD := (M.hasDerivAt_cylDrift_and_cylQuad hdom ha (m 0) (m 1)).1.deriv
  rw [hderD]
  have hprod : |nativeRadialDrift M t| *
      (|M.cylDrift (m 0) (m 1) t|+nativeGap M m t)≤2*B^2*N := by
    calc
      _ ≤ B*(B*N+B*N) := mul_le_mul hd (add_le_add hD hKup) (by positivity) (by positivity)
      _ = _ := by ring
  linarith [hD'.trans (mul_le_of_le_one_right (by positivity) hr1),hK',hprod]

def criticalCorrectionScale (n : ℕ) : ℝ := 1/(criticalRadialScale n)^2

theorem criticalCorrectionScale_pos (n : ℕ) : 0<criticalCorrectionScale n := by
  unfold criticalCorrectionScale
  positivity [(criticalRadialScale_mem n).1]

theorem critical_scales_sqrt (n : ℕ) :
    let x := Real.sqrt (criticalRadialScale n)
    criticalCorrectionScale n=1/x^4 ∧ criticalFrequency n=1/x^6 ∧ criticalGapScale n=1/x^5 := by
  intro x
  have hr := (criticalRadialScale_mem n).1
  have hx : 0<x := Real.sqrt_pos.mpr hr
  have hxx : x^2=criticalRadialScale n := Real.sq_sqrt hr.le
  rw [criticalCorrectionScale,criticalFrequency,criticalGapScale,← hxx,Real.sqrt_sq hx.le]
  change 1/(x^2)^2=1/x^4 ∧ 1/(x^2)^3=1/x^6 ∧ x/(x^2)^3=1/x^5
  refine ⟨by ring,by ring,?_⟩
  field_simp [hx.ne']

theorem criticalRiccati_window {R B κ : ℝ} (hκ : 0<κ) :
    ∀ᶠ n in atTop,
      R*criticalFrequency n+B*criticalCorrectionScale n+(criticalCorrectionScale n)^2≤
        2*(κ*criticalGapScale n)*criticalCorrectionScale n ∧
      B+2*criticalCorrectionScale n<2*(κ*criticalGapScale n) := by
  let x := fun n => Real.sqrt (criticalRadialScale n)
  have hzero : Tendsto x atTop (𝓝 0) := by
    simpa [x,Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp criticalRadial_limit)
  have h1 : Tendsto (fun n => R*(x n)^3+B*(x n)^5+x n) atTop (𝓝 0) := by
    simpa using (((hzero.pow 3).const_mul R).add ((hzero.pow 5).const_mul B)).add hzero
  have h2 : Tendsto (fun n => B*(x n)^5+2*x n) atTop (𝓝 0) := by
    simpa using ((hzero.pow 5).const_mul B).add (hzero.const_mul (2:ℝ))
  filter_upwards [h1.eventually_lt_const (show 0<2*κ by positivity),
    h2.eventually_lt_const (show 0<2*κ by positivity)] with n hn1 hn2
  have hx : 0<x n := Real.sqrt_pos.mpr (criticalRadialScale_mem n).1
  obtain ⟨hA,hN,hS⟩ := critical_scales_sqrt n
  change criticalCorrectionScale n=1/(x n)^4 at hA
  change criticalFrequency n=1/(x n)^6 at hN
  change criticalGapScale n=1/(x n)^5 at hS
  rw [hA,hN,hS]
  constructor
  · apply le_of_lt
    apply (mul_lt_mul_iff_of_pos_right (pow_pos hx 9)).mp
    calc
      _ = R*(x n)^3+B*(x n)^5+x n := by field_simp [hx.ne']
      _ < 2*κ := hn1
      _ = _ := by field_simp [hx.ne']
  · apply (mul_lt_mul_iff_of_pos_right (pow_pos hx 5)).mp
    calc
      _ = B*(x n)^5+2*x n := by field_simp [hx.ne']
      _ < 2*κ := hn2
      _ = _ := by field_simp [hx.ne']

theorem criticalNative_exact_modes_eventually (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁≠0 ∨ Ω₂≠0) :
    let M := criticalModel3 Ω₁ Ω₂ hΩ
    let L := Real.log 2
    ∃ h κ : ℝ, 0<h ∧ h<L/4 ∧ 0<κ ∧
      ∀ᶠ n in atTop,
        Nonempty (NativeExactMode M (criticalMode Ω₁ Ω₂ n)
          (criticalTime n-L-h) (criticalTime n+h) (criticalCorrectionScale n)) ∧
        (∀ s∈Icc (-L-h) h, κ*criticalGapScale n≤
          nativeGap M (criticalMode Ω₁ Ω₂ n) (criticalTime n+s)) ∧
        (∀ s∈Icc (-h) h, κ*criticalGapScale n≤
          nativeGap M (criticalMode Ω₁ Ω₂ n) (criticalTime n+s)-
          nativeGap M (criticalMode Ω₁ Ω₂ (n+1)) (criticalTime n+s)) := by
  intro M L
  have hL : 0<L := Real.log_pos (by norm_num)
  obtain ⟨h,c,hh,hhL,hc,hg⟩ := criticalModel_native_gap_eventually Ω₁ Ω₂ hΩ
  let κ := c/2
  have hκ : 0<κ := by dsimp [κ]; positivity
  have hlu : -L-h≤h := by linarith
  obtain ⟨B,hB,hbound⟩ := criticalNative_symbol_bounds Ω₁ Ω₂ hΩ hlu
  have hd := criticalModel_native_domain_eventually Ω₁ Ω₂ hΩ hlu
  let R0 := B+B^2/κ+2*B^2
  have hR0 : 0≤R0 := by dsimp [R0]; positivity
  have hwindow := criticalRiccati_window (R := R0) (B := B) hκ
  refine ⟨h,κ,hh,hhL,hκ,?_⟩
  filter_upwards [hg,hbound,hd,hwindow] with n hn hbound hdom hw
  let r := criticalRadialScale n
  let N := criticalFrequency n
  let S := criticalGapScale n
  let A := criticalCorrectionScale n
  have hr := criticalRadialScale_mem n
  have hN : 0<N := by unfold N criticalFrequency; positivity [hr.1]
  have hS := criticalGapScale_pos n
  have hA := criticalCorrectionScale_pos n
  have hSeq : S=N*Real.sqrt r := by unfold S N r criticalGapScale criticalFrequency; ring
  let t₀ := criticalTime n
  let a := t₀-L-h
  let b := t₀+h
  let m := criticalMode Ω₁ Ω₂ n
  have hconv (t : ℝ) (ht : t∈Icc a b) : t-t₀∈Icc (-L-h) h ∧ t=t₀+(t-t₀) := by
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,by ring⟩
  refine ⟨?_,hn.1,hn.2⟩
  apply exists_native_exact_mode M m (k := κ*S) (B := B) (R := R0*N)
    (by linarith) (mul_pos hκ hS) hA.le (by linarith) (mul_nonneg hR0 hN.le)
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]; exact hdom _ hs
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]; exact hn.1 _ hs
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]; exact (hbound _ hs).2.2.2.2
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]
    have hgap : κ*N*Real.sqrt r≤nativeGap M m (t₀+(t-t₀)) := by
      rw [mul_assoc,← hSeq]; exact hn.1 _ hs
    have hb := hbound _ hs
    exact criticalNative_residual_bound M m hB hN hr.1 hr.2 hκ
      (hdom _ hs).1 (hdom _ hs).2.ne' hgap hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
  · exact hw.1
  · exact hw.2

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
