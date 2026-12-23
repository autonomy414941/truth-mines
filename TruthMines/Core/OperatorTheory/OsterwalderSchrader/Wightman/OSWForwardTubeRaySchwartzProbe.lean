import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeMaskedExponentialProbe

noncomputable section
open Complex Set Filter Function
open scoped Topology ContDiff SchwartzMap BigOperators

namespace OSWForwardTubeRaySchwartz
open OSWForwardTubeExponentialJets OSWForwardTubeMaskedExponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem real_exp_sub_one_le_of_upper {s b : ℝ} (hb : 0≤b) (hs : s≤b) :
    |Real.exp s-1|≤Real.exp b*|s| := by
  by_cases h : 0≤s
  · have hpos : 0≤Real.exp s-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr h)
    rw [abs_of_nonneg hpos,abs_of_nonneg h]
    have hl : 1-Real.exp (-s)≤s := by linarith [Real.add_one_le_exp (-s)]
    calc
      _ = Real.exp s*(1-Real.exp (-s)) := by rw [mul_sub,mul_one,←Real.exp_add,add_neg_cancel,Real.exp_zero]
      _ ≤ Real.exp s*s := mul_le_mul_of_nonneg_left hl (Real.exp_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) h
  · have h' : s≤0 := le_of_not_ge h
    have hneg : Real.exp s-1≤0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr h')
    rw [abs_of_nonpos hneg,abs_of_nonpos h']
    exact (by linarith [Real.add_one_le_exp s] : -(Real.exp s-1)≤-s).trans
      (le_mul_of_one_le_left (neg_nonneg.mpr h') (Real.one_le_exp_iff.mpr hb))

def realDamping (l : E→L[ℝ]ℝ) (t : ℝ) : E→L[ℝ]ℂ :=
  (-t:ℝ) • (Complex.ofRealCLM.comp l)

@[simp] theorem realDamping_apply (l : E→L[ℝ]ℝ) (t : ℝ) (p : E) :
    realDamping l t p=((-(t*l p):ℝ):ℂ) := by simp [realDamping]

/-- Keep the same cutoff already built into `f`. At strictly
positive regulator it has exponential decay on that support. -/
def dampedSchwartz (f : 𝓢(E,ℂ)) (l : E→L[ℝ]ℝ) {a b : ℝ} (ha : 0<a)
    (h : ∀ p∈tsupport (f:E→ℂ), a*‖p‖-b≤l p) (t : ℝ) : 𝓢(E,ℂ) :=
  if ht : 0<t then
    maskedExponential f.hasTemperateGrowth (realDamping l t) (mul_pos ht ha) (t*b)
      (fun p hp => by
        rw [realDamping_apply,ofReal_re]
        have he := mul_le_mul_of_nonneg_left (h p hp) ht.le
        linarith [show t*(a*‖p‖-b)=t*a*‖p‖-t*b by ring])
  else f

theorem dampedSchwartz_apply (f : 𝓢(E,ℂ)) (l : E→L[ℝ]ℝ) {a b : ℝ} (ha : 0<a)
    (h : ∀ p∈tsupport (f:E→ℂ), a*‖p‖-b≤l p) {t : ℝ} (ht : 0<t) (p : E) :
    dampedSchwartz f l ha h t p=f p*Complex.exp (realDamping l t p) := by
  simp only [dampedSchwartz,dite_eq_left ht,maskedExponential_apply]

private theorem expDamping_sub_jet_bound (l : E→L[ℝ]ℝ) {b : ℝ} (hb : 0≤b) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {t : ℝ}, 0≤t → t≤1 → ∀ p : E, -b≤l p →
      ‖iteratedFDeriv ℝ n (fun x=>Complex.exp (realDamping l t x)-1) p‖ ≤ C*t*(1+‖p‖) := by
  let L := ‖Complex.ofRealCLM.comp l‖
  have hL : 0≤L := norm_nonneg _
  have hi (t : ℝ) (ht : 0≤t) : ‖realDamping l t‖=t*L := by
    simp [realDamping,L,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  by_cases hn : n=0
  · subst n
    refine ⟨Real.exp b*L,by positivity,fun {t} ht ht₁ p hp=>?_⟩
    rw [norm_iteratedFDeriv_zero]
    have hp' : -(t*l p)≤b := by
      have he := mul_le_mul_of_nonneg_left hp ht
      have he' := mul_le_mul_of_nonneg_right ht₁ hb
      linarith
    have hLp : |-(t*l p)|≤t*L*‖p‖ := by
      have he := (realDamping l t).le_opNorm p
      rwa [hi t ht,realDamping_apply,Complex.norm_real,Real.norm_eq_abs] at he
    have he := real_exp_sub_one_le_of_upper hb hp'
    have hf : ‖Complex.exp (realDamping l t p)-1‖=|Real.exp (-(t*l p))-1| := by
      rw [realDamping_apply,←Complex.ofReal_exp,←Complex.ofReal_one,←Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs]
    rw [hf]
    apply (he.trans (mul_le_mul_of_nonneg_left hLp (Real.exp_nonneg _))).trans
    calc
      _ = (Real.exp b*L*t)*‖p‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg p]) (by positivity)
  · refine ⟨Real.exp b*L^n,by positivity,fun {t} ht ht₁ p hp=>?_⟩
    have hcont : ContDiff ℝ (n:ℕ) (fun x=>Complex.exp (realDamping l t x)) := (realDamping l t).contDiff.cexp
    change ‖iteratedFDeriv ℝ n ((fun x=>Complex.exp (realDamping l t x))-(fun _=>1)) p‖≤_
    rw [iteratedFDeriv_sub_apply hcont.contDiffAt contDiffAt_const,
      iteratedFDeriv_const_of_ne hn]
    rw [Pi.zero_apply,sub_zero]
    have hExp : Real.exp (realDamping l t p).re≤Real.exp b := by
      rw [realDamping_apply,ofReal_re]
      apply Real.exp_le_exp.mpr
      have he := mul_le_mul_of_nonneg_left hp ht
      have he' := mul_le_mul_of_nonneg_right ht₁ hb
      linarith
    have hpow : t^n≤t := by
      have hn' : 1≤n := Nat.one_le_iff_ne_zero.mpr hn
      simpa using pow_le_pow_of_le_one ht ht₁ hn'
    refine (iteratedFDeriv_linear_exp_norm _ _ _).trans ?_
    rw [hi t ht,mul_pow]
    calc
      _ ≤ Real.exp b*(t*L^n) := mul_le_mul hExp (mul_le_mul_of_nonneg_right hpow (by positivity))
        (by positivity) (Real.exp_nonneg _)
      _ = (Real.exp b*L^n*t)*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg p]) (by positivity)

/-- Every weighted derivative converges with a uniform linear rate;
bounded pointwise convergence alone would not suffice here. -/
theorem dampedSchwartz_seminorm_bound (f : 𝓢(E,ℂ)) (l : E→L[ℝ]ℝ) {a b : ℝ} (ha : 0<a) (hb : 0≤b)
    (h : ∀ p∈tsupport (f:E→ℂ), a*‖p‖-b≤l p) (k n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {t : ℝ}, 0<t → t≤1 →
      SchwartzMap.seminorm ℂ k n (dampedSchwartz f l ha h t-f) ≤ C*t := by
  classical
  choose A hA using (fun j : ℕ => f.decay' k j)
  choose B hB using (fun j : ℕ => f.decay' (k+1) j)
  choose J hJ hJets using expDamping_sub_jet_bound l hb
  let D (i : ℕ) : ℝ := (n.choose i:ℝ)*(max 0 (A i)+max 0 (B i))*J (n-i)
  have hD (i : ℕ) : 0≤D i := by
    have := hJ (n-i)
    dsimp [D]; positivity
  let C := ∑ i∈Finset.range (n+1),D i
  have hC : 0≤C := Finset.sum_nonneg fun i _=>hD i
  refine ⟨C,hC,fun {t} ht ht₁=>?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (mul_nonneg hC ht.le) ?_
  intro p
  let d (x : E) := Complex.exp (realDamping l t x)-1
  have e : ((dampedSchwartz f l ha h t-f : 𝓢(E,ℂ)):E→ℂ)=(fun x=>f x*d x) := by
    funext x
    simp only [SchwartzMap.sub_apply,dampedSchwartz_apply f l ha h ht,d,mul_sub,mul_one]
  rw [e]
  by_cases hp : p∈tsupport (f:E→ℂ)
  · have hp' : -b≤l p := (by linarith [mul_nonneg ha.le (norm_nonneg p)] : -b≤a*‖p‖-b).trans (h p hp)
    have hs : ContDiff ℝ ∞ d := (realDamping l t).contDiff.cexp.sub contDiff_const
    have he := norm_iteratedFDeriv_mul_le f.smooth' hs p (n:=n) (by simp)
    apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
    rw [Finset.mul_sum]
    dsimp only [C]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hA' : ‖p‖^k*‖iteratedFDeriv ℝ i (f:E→ℂ) p‖≤max 0 (A i) :=
      (hA i p).trans (le_max_right _ _)
    have hB' : ‖p‖^(k+1)*‖iteratedFDeriv ℝ i (f:E→ℂ) p‖≤max 0 (B i) :=
      (hB i p).trans (le_max_right _ _)
    have hj : ‖iteratedFDeriv ℝ (n-i) d p‖≤J (n-i)*t*(1+‖p‖) :=
      hJets (n-i) ht.le ht₁ p hp'
    calc
      _ ≤ ‖p‖^k*((n.choose i:ℝ)*‖iteratedFDeriv ℝ i (f:E→ℂ) p‖*(J (n-i)*t*(1+‖p‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (by positivity)) (by positivity)
      _ = (‖p‖^k*‖iteratedFDeriv ℝ i (f:E→ℂ) p‖+
            ‖p‖^(k+1)*‖iteratedFDeriv ℝ i (f:E→ℂ) p‖)*((n.choose i:ℝ)*J (n-i)*t) := by
        rw [pow_succ]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (add_le_add hA' hB') (by have := hJ (n-i); positivity)).trans_eq
        (by dsimp [D]; ring)
  · have hU : ∀ᶠ x : E in 𝓝 p, x∉tsupport (f:E→ℂ) :=
      (isClosed_tsupport (f:E→ℂ)).isOpen_compl.mem_nhds hp
    have h0 : (fun x=>f x*d x)=ᶠ[𝓝 p] (fun _=>0) := hU.mono fun x hx=>show f x*d x=0 by
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
    rw [(h0.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds]
    simp [iteratedFDeriv_fun_zero]
    exact mul_nonneg hC ht.le

theorem dampedSchwartz_tendsto (f : 𝓢(E,ℂ)) (l : E→L[ℝ]ℝ) {a b : ℝ} (ha : 0<a) (hb : 0≤b)
    (h : ∀ p∈tsupport (f:E→ℂ), a*‖p‖-b≤l p) :
    Tendsto (dampedSchwartz f l ha h) (𝓝[>] (0:ℝ)) (𝓝 f) := by
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ f).2
  rintro ⟨k,n⟩ ε hε
  obtain ⟨C,_,hC⟩ := dampedSchwartz_seminorm_bound f l ha hb h k n
  have hT : Tendsto (fun t : ℝ=>C*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht := (continuous_id.tendsto (0:ℝ)).const_mul C
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hI : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t≤1 := by
    have h : ∀ᶠ t : ℝ in 𝓝 0,t<1 := Iio_mem_nhds zero_lt_one
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ ht=>ht.le
  filter_upwards [hI,self_mem_nhdsWithin,hT.eventually (Iio_mem_nhds hε)] with t ht h0 he
  exact (hC (show 0<t from h0) ht).trans_lt he

#print axioms dampedSchwartz_seminorm_bound
#print axioms dampedSchwartz_tendsto
end OSWForwardTubeRaySchwartz
