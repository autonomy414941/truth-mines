module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.DerivativeDetection
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.DetectorEnergy
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.PresiftedHybrid
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gallagher's classical log-free zero-density estimate

The full family of primitive Dirichlet characters, with independent conductor and height
cutoffs. We integrate the actual short zero windows, detecting zeros by large derivatives
and then prime-supported polynomials. Gallagher's pre-sifted hybrid inequality eliminates
the logarithmic loss. The exponent and implied constant are absolute, not numerically
optimized. No critical-line theorem is used.

References: Gallagher, Invent. Math. 11 (1970), 329–339; Thorner and Zaman,
arXiv:2208.11123v4, (1.3) and §§4–5; Pintz, arXiv:1804.05552, §2.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Metric Set MeasureTheory
open scoped BigOperators Classical

private theorem detector_family_mean :
    ∃ C : ℝ, 0<C ∧ ∀ (Q : ℕ) (T η K : ℝ) (k : ℕ),
      1≤Q → 1≤T → 0<η → η≤1 → 1≤K →
      let lg := Real.log ((Q:ℝ)*(T+3))
      (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Icc (-(T+η)) (T+η),
          ‖densityPrimePolynomial χ η (Real.exp (20*lg)) (Real.exp (400*K*lg)) t k‖^2) ≤
        C*K^2*(η*lg)^2/lg := by
  obtain ⟨C,hC,hSieve⟩ := LargeSieve.presifted_hybrid_large_sieve_unweighted
  obtain ⟨E,hE,hEnergy⟩ := density_prime_energy
  refine ⟨C*E*400^2,by positivity,?_⟩
  intro Q T η K k hQ hT hη hη' hK
  let R := (Q:ℝ)*(T+3)
  let lg := Real.log R
  let U := 400*K*lg
  let X := Real.exp (20*lg)
  let Y := Real.exp U
  let Z := ⌈R^2⌉₊
  have hQR : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hR : 4≤R := by dsimp [R]; nlinarith
  have hR0 : 0<R := by linarith
  have hRq : (Q:ℝ)≤R := by dsimp [R]; nlinarith
  have hRt : T+η≤R := by dsimp [R]; nlinarith
  have hlg : 1≤lg := (Real.le_log_iff_exp_le hR0).mpr ((Real.exp_one_lt_three : Real.exp 1<3).le.trans (by linarith))
  have hlg0 : 0<lg := by linarith
  have hU : 1≤U := by dsimp [U]; nlinarith
  have hZlow : R^2≤(Z:ℝ) := Nat.le_ceil _
  have hZup : (Z:ℝ)≤2*R^2 := by
    have := Nat.ceil_lt_add_one (show 0≤R^2 by positivity)
    dsimp [Z]
    nlinarith
  have hQZ : Q<Z := by exact_mod_cast (show (Q:ℝ)<(Z:ℝ) by nlinarith)
  have hZlog : lg≤Real.log ((Z:ℝ)/Q) := by
    apply Real.log_le_log hR0
    apply (le_div_iff₀ (by linarith : 0<(Q:ℝ))).mpr
    exact (mul_le_mul_of_nonneg_left hRq hR0.le).trans (by simpa [pow_two] using hZlow)
  have hX : X=R^20 := by
    dsimp [X,lg]
    rw [show 20*Real.log R=((20:ℕ):ℝ)*Real.log R by norm_num,Real.exp_nat_mul,Real.exp_log hR0]
  have hZx : (Z:ℝ)<X := by
    rw [hX]
    calc
      _ ≤ 2*R^2 := hZup
      _ ≤ R^3 := by nlinarith
      _ < _ := pow_lt_pow_right₀ (by linarith : 1<R) (by norm_num)
  have hB : (Z:ℝ)^2*(T+η)≤X := by
    rw [hX]
    calc
      _ ≤ (2*R^2)^2*R := by gcongr
      _ = 4*R^5 := by ring
      _ ≤ R*R^5 := mul_le_mul_of_nonneg_right hR (by positivity)
      _ = R^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith : 1≤R) (by norm_num)
  have hsupport (n : ℕ) (hn : n∈Finset.Icc 1 ⌈Y⌉₊)
      (ha : densityPrimeCoeff η X Y k n≠0) (p : ℕ) (hp : p.Prime) (hpZ : p≤Z) : ¬p∣n := by
    have h : n.Prime ∧ X<(n:ℝ) ∧ (n:ℝ)≤Y := by
      by_contra h
      exact ha (by simp [densityPrimeCoeff,h])
    intro hd
    have he := (Nat.dvd_prime h.1).mp hd
    rcases he with h1 | h2
    · exact hp.ne_one h1
    · subst p
      have : (n:ℝ)≤Z := by exact_mod_cast hpZ
      linarith [h.2.1]
  have hs := hSieve ⌈Y⌉₊ Q Z hQ hQZ (T+η) (by linarith)
    (densityPrimeCoeff η X Y k) hsupport
  have he := hEnergy η U X ((Z:ℝ)^2*(T+η)) hη.le hU (by positivity) hB k
  change (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∫ t in Icc (-(T+η)) (T+η), ‖densityPrimePolynomial χ η X Y t k‖^2) ≤ _
  change _ ≤ C/Real.log ((Z:ℝ)/Q) * _ at hs
  calc
    _ ≤ C/Real.log ((Z:ℝ)/Q) *
      (∑ n ∈ Finset.Icc 1 ⌈Y⌉₊, ((n:ℝ)+(Z:ℝ)^2*(T+η))*‖densityPrimeCoeff η X Y k n‖^2) :=
        hs
    _ ≤ (C/lg)*(E*η^2*U^2) := by
      exact mul_le_mul (div_le_div_of_nonneg_left hC.le hlg0 hZlog) he
        (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = _ := by dsimp [U]; ring

private theorem prime_detector_gap {M : ℕ} (hM : 1≤M) :
    Real.exp (-15*(M:ℝ))+3*Real.exp (-20*(M:ℝ))≤Real.exp (-14*(M:ℝ)) := by
  have hMR : (1:ℝ)≤M := by exact_mod_cast hM
  have h1 : Real.exp (-(M:ℝ))≤1/2 := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (M:ℝ)])
  have h6 : Real.exp (-6*(M:ℝ))≤1/6 := by
    rw [show -6*(M:ℝ)=-(6*(M:ℝ)) by ring,Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (6*(M:ℝ))])
  rw [show -15*(M:ℝ)= -14*(M:ℝ)+(-(M:ℝ)) by ring,Real.exp_add,
    show -20*(M:ℝ)= -14*(M:ℝ)+(-6*(M:ℝ)) by ring,Real.exp_add]
  nlinarith [mul_nonneg (Real.exp_pos (-14*(M:ℝ))).le (sub_nonneg.mpr h1),
    mul_nonneg (Real.exp_pos (-14*(M:ℝ))).le (sub_nonneg.mpr h6)]

private theorem dirichlet_density_small_scale :
    ∃ C K ε : ℝ, 0<C ∧ 0<K ∧ 0<ε ∧ ε≤1/8 ∧
      ∀ (Q : ℕ) (σ T η : ℝ), 1≤Q → 1≤T → 0<η → η≤ε →
        1≤η*Real.log ((Q:ℝ)*(T+3)) → 1-η≤σ →
        dirichletFamilyZeroCount Q σ T≤C*Real.exp (K*η*Real.log ((Q:ℝ)*(T+3))) := by
  obtain ⟨Kd,ed,hKd,hed,hed',hDetect⟩ := density_derivative_detection
  obtain ⟨Kt,hKt,hTail⟩ := density_prime_truncation
  obtain ⟨E,hE,hMean⟩ := detector_family_mean
  obtain ⟨D,hD,hShort⟩ := density_short_count_bound
  let K := max Kd Kt
  have hK40 : 40≤K := hKd.trans (le_max_left _ _)
  have hK : 0<K := by linarith
  let ε := min ed (1/(100*K))
  have hε : 0<ε := lt_min hed (by positivity)
  have hεd : ε≤ed := min_le_left _ _
  have hεt : ε≤1/(100*K) := min_le_right _ _
  have hε8 := hεd.trans hed'
  let C := D*E*K^2*(2*K+1)
  let F := 60*K+3
  refine ⟨C,F,ε,by positivity,by positivity,hε,hε8,?_⟩
  intro Q σ T η hQ hT hη hηε hηlog hσ
  let R := (Q:ℝ)*(T+3)
  let lg := Real.log R
  let X := Real.exp (20*lg)
  let Y := Real.exp (400*K*lg)
  let M := ⌈K*η*lg⌉₊
  let u := η*lg
  let J := Finset.Icc M (2*M)
  let fac := 2*D*u*Real.exp (30*(M:ℝ))
  have hu : 1≤u := hηlog
  have hu0 : 0<u := by linarith
  have hη8 := hηε.trans hε8
  have hη1 : η≤1 := by linarith
  have hQR : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hR : 4≤R := by dsimp [R]; nlinarith
  have hR0 : 0<R := by linarith
  have hlg : 1≤lg := (Real.le_log_iff_exp_le hR0).mpr ((Real.exp_one_lt_three : Real.exp 1<3).le.trans (by linarith))
  have hlg0 : 0<lg := by linarith
  have hM : K*η*lg≤M := Nat.le_ceil _
  have hM' : (M:ℝ)≤2*K*η*lg := by
    have hceil := Nat.ceil_lt_add_one (show 0≤K*η*lg by positivity)
    change (M:ℝ)<K*η*lg+1 at hceil
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hu)]
  have hM40 : (40:ℝ)≤M := hK40.trans ((le_mul_of_one_le_right hK.le hu).trans_eq (by ring) |>.trans hM)
  have hM1 : 1≤M := by exact_mod_cast (show (1:ℝ)≤M by linarith)
  have hfac : 0<fac := by dsimp [fac]; positivity
  have hPoint {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (hqQ : q≤Q) (hχ : χ.IsPrimitive) (t : ℝ) (ht : t∈Icc (-(T+η)) (T+η)) :
      dirichletShortZeroCount χ σ T η t ≤ fac*(∑ k ∈ J, ‖densityPrimePolynomial χ η X Y t k‖^2) := by
    have ht' : |t|≤T+η := abs_le.mpr ⟨ht.1,ht.2⟩
    have hq0 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
    have hlog : Real.log ((q:ℝ)*(|t|+2))≤lg := by
      apply Real.log_le_log (by positivity)
      dsimp [R]
      have hqQ' : (q:ℝ)≤Q := by exact_mod_cast hqQ
      exact mul_le_mul hqQ' (by linarith) (by positivity) (by positivity)
    have hcount : dirichletShortZeroCount χ σ T η t≤2*D*u := by
      calc _ ≤ D*(1+η*Real.log ((q:ℝ)*(|t|+2))) := hShort χ σ T η t hη hη8 hσ
        _ ≤ D*(1+u) := by dsimp [u]; gcongr
        _ ≤ _ := by nlinarith
    by_cases hpos : 0<dirichletShortZeroCount χ σ T η t
    · have htarget : ∃ w : ℂ, 0<w.re ∧ w.re<1 ∧ 1-η≤w.re ∧ |w.im-t|≤η ∧ LFunction χ w=0 := by
        let S := (dirichletZeroBox χ σ T).filter (fun z => |z.im-t|≤η)
        have hS : S.Nonempty := by
          by_contra h
          have he := Finset.not_nonempty_iff_eq_empty.mp h
          change 0 < ∑ z ∈ S,(analyticOrderNatAt (poleFreeLFunction χ) z:ℝ) at hpos
          simp [he] at hpos
        obtain ⟨w,hw⟩ := hS
        obtain ⟨hb,htw⟩ := Finset.mem_filter.mp hw
        obtain ⟨h0,h1,hβ,_,hz⟩ := (mem_dirichletZeroBox χ).mp hb
        exact ⟨w,h0,h1,hσ.trans hβ,htw,hz⟩
      have hMd : Kd*η*lg≤M := by
        calc _ = Kd*(η*lg) := by ring
          _ ≤ K*(η*lg) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = K*η*lg := by ring
          _ ≤ _ := hM
      obtain ⟨k,hk,hLarge⟩ := hDetect χ hχ η t lg M hη (hηε.trans hεd) hu hlog hMd htarget
      have hkm := (Finset.mem_Icc.mp hk).1
      have hkM := (Finset.mem_Icc.mp hk).2
      have htail := hTail χ K η t lg M k (le_max_right _ _) hη (hηε.trans hεt) hu hM hM' hkm hkM
      change ‖densityLogDerivative χ η t k+densityPrimePolynomial χ η X Y t k‖≤_ at htail
      have htriangle := norm_sub_le (densityLogDerivative χ η t k+densityPrimePolynomial χ η X Y t k)
        (densityPrimePolynomial χ η X Y t k)
      rw [add_sub_cancel_right] at htriangle
      have hpoly : Real.exp (-15*(M:ℝ))≤‖densityPrimePolynomial χ η X Y t k‖ := by
        linarith [prime_detector_gap hM1]
      have hsum : Real.exp (-30*(M:ℝ))≤∑ k ∈ J,‖densityPrimePolynomial χ η X Y t k‖^2 := by
        rw [show -30*(M:ℝ)=((2:ℕ):ℝ)*(-15*(M:ℝ)) by push_cast; ring, Real.exp_nat_mul]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le hpoly _).trans
          (Finset.single_le_sum (f := fun j : ℕ => ‖densityPrimePolynomial χ η X Y t j‖^2)
            (fun j _ => sq_nonneg _) (show k∈J from hk))
      have hsum' : 1≤Real.exp (30*(M:ℝ))*(∑ k ∈ J,‖densityPrimePolynomial χ η X Y t k‖^2) := by
        have h := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (30*(M:ℝ))).le
        rw [← Real.exp_add,show 30*(M:ℝ)+ -30*(M:ℝ)=0 by ring,Real.exp_zero] at h
        exact h
      calc
        _ ≤ 2*D*u := hcount
        _ ≤ (2*D*u)*(Real.exp (30*(M:ℝ))*∑ k ∈ J,‖densityPrimePolynomial χ η X Y t k‖^2) :=
          le_mul_of_one_le_right (by positivity) hsum'
        _ = _ := by dsimp [fac]; ring
    · have hf0 : 0≤∑ k ∈ J,‖densityPrimePolynomial χ η X Y t k‖^2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hz := le_antisymm (le_of_not_gt hpos) (dirichletShortZeroCount_nonneg χ σ T η t)
      rw [hz]
      exact mul_nonneg hfac.le hf0
  have hInt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (hqQ : q≤Q) (hχ : χ.IsPrimitive) :
      2*η*dirichletZeroBoxCount χ σ T ≤
        fac*(∑ k ∈ J,∫ t in Icc (-(T+η)) (T+η),‖densityPrimePolynomial χ η X Y t k‖^2) := by
    let I := Icc (-(T+η)) (T+η)
    have h1i : IntegrableOn (dirichletShortZeroCount χ σ T η) I :=
      (dirichletShortZeroCount_integrable χ σ T η).integrableOn
    have hki (k : ℕ) : IntegrableOn (fun t => ‖densityPrimePolynomial χ η X Y t k‖^2) I :=
      ((densityPrimePolynomial_continuous χ η X Y k).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have h2i : IntegrableOn (fun t => fac*(∑ k ∈ J,‖densityPrimePolynomial χ η X Y t k‖^2)) I := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      exact (continuous_const.mul (continuous_finsetSum _ (fun k _ =>
        (densityPrimePolynomial_continuous χ η X Y k).norm.pow 2))).continuousOn
    have hi := setIntegral_mono_on h1i h2i measurableSet_Icc (fun t ht => hPoint χ hqQ hχ t ht)
    change (∫ t in Icc (-(T+η)) (T+η), dirichletShortZeroCount χ σ T η t) ≤ _ at hi
    rw [show -(T+η)= -T-η by ring,dirichletShortZeroCount_integral χ σ T η hη] at hi
    rw [integral_const_mul,integral_finsetSum _ (fun k _ => hki k)] at hi
    exact hi
  let E₀ := E*K^2*u^2/lg
  let I := fun q (χ : DirichletCharacter ℂ q) k =>
    ∫ t in Icc (-(T+η)) (T+η),‖densityPrimePolynomial χ η X Y t k‖^2
  have hFamily : 2*η*dirichletFamilyZeroCount Q σ T ≤ fac*(∑ k ∈ J,E₀) := by
    calc
      _ = ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          2*η*dirichletZeroBoxCount χ σ T := by simp [dirichletFamilyZeroCount,Finset.mul_sum]
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          fac*∑ k ∈ J,I q χ k := by
        apply Finset.sum_le_sum
        intro q hq
        let : NeZero q := ⟨(Nat.zero_lt_one.trans_le (Finset.mem_Icc.mp hq).1).ne'⟩
        apply Finset.sum_le_sum
        intro χ hχ
        exact hInt χ (Finset.mem_Icc.mp hq).2 (Finset.mem_filter.mp hχ).2
      _ = fac*∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ∑ k ∈ J,I q χ k := by simp only [Finset.mul_sum]
      _ = fac*∑ k ∈ J,∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          I q χ k := by
        congr 1
        calc
          _ = ∑ q ∈ Finset.Icc 1 Q,∑ k ∈ J,∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,I q χ k := by
            apply Finset.sum_congr rfl; intro q _; rw [Finset.sum_comm]
          _ = _ := Finset.sum_comm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hfac.le
        apply Finset.sum_le_sum
        intro k _
        exact hMean Q T η K k hQ hT hη hη1 (by linarith)
  have hcard : J.card=M+1 := by dsimp [J]; rw [Nat.card_Icc]; omega
  rw [Finset.sum_const,hcard,nsmul_eq_mul] at hFamily
  have hFinal : dirichletFamilyZeroCount Q σ T≤fac*((M+1:ℕ):ℝ)*E₀/(2*η) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hMplus : ((M+1:ℕ):ℝ)≤(2*K+1)*u := by push_cast; nlinarith
  have he60 : Real.exp (30*(M:ℝ))≤Real.exp (60*K*u) := by apply Real.exp_le_exp.mpr; nlinarith
  have huExp : u≤Real.exp u := by linarith [Real.add_one_le_exp u]
  calc
    _ ≤ _ := hFinal
    _ = (D*E*K^2)*u^2*((M+1:ℕ):ℝ)*Real.exp (30*(M:ℝ)) := by
      dsimp [fac,E₀,u]
      field_simp
    _ ≤ (D*E*K^2)*u^2*((2*K+1)*u)*Real.exp (60*K*u) := by gcongr
    _ = C*u^3*Real.exp (60*K*u) := by dsimp [C]; ring
    _ ≤ C*(Real.exp u)^3*Real.exp (60*K*u) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, mul_assoc,← Real.exp_add]
      dsimp [F,u]
      congr 2
      ring

/-- **Gallagher's classical log-free density estimate.** The multiplicity-weighted sum over
all primitive characters up to Q and the actual nontrivial zeros in the closed rectangle
is bounded with absolute constants and no logarithmic multiplier. The proof is classical
and independent of any assertion that the nontrivial zeros lie on the critical line. -/
theorem gallagher_log_free_zero_density :
    ∃ C K : ℝ, 0<C ∧ 0<K ∧ ∀ (Q : ℕ) (σ T : ℝ),
      1≤Q → 0≤σ → σ≤1 → 1≤T →
      dirichletFamilyZeroCount Q σ T ≤
        C*Real.exp (K*(1-σ)*Real.log ((Q:ℝ)*(T+3))) := by
  obtain ⟨A,K,ε,hA,hK,hε,hε8,hSmall⟩ := dirichlet_density_small_scale
  obtain ⟨B,hB,hCoarse⟩ := dirichlet_family_zero_count_coarse
  let K' := max K (5/ε)
  let C := A*Real.exp K+B*Real.exp (5/ε)+B
  have hK' : 0<K' := hK.trans_le (le_max_left _ _)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,K',hC,hK',?_⟩
  intro Q σ T hQ _hσ0 hσ1 hT
  let R := (Q:ℝ)*(T+3)
  let lg := Real.log R
  let δ := 1-σ
  let η := max δ (1/lg)
  have hδ : 0≤δ := by dsimp [δ]; linarith
  have hQR : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hR : 4≤R := by dsimp [R]; nlinarith
  have hR0 : 0<R := by linarith
  have hlg : 1≤lg := (Real.le_log_iff_exp_le hR0).mpr ((Real.exp_one_lt_three : Real.exp 1<3).le.trans (by linarith))
  have hlg0 : 0<lg := by linarith
  have hη : 0<η := (by positivity : 0<1/lg).trans_le (le_max_right _ _)
  have hηlg : 1≤η*lg := by
    change 1≤max δ (1/lg)*lg
    simpa [one_div,hlg0.ne'] using mul_le_mul_of_nonneg_right (le_max_right δ (1/lg)) hlg0.le
  have hηδ : δ≤η := le_max_left _ _
  change dirichletFamilyZeroCount Q σ T≤C*Real.exp (K'*δ*lg)
  by_cases hηε : η≤ε
  · have hbound := hSmall Q σ T η hQ hT hη hηε hηlg (by dsimp [δ] at hηδ; linarith)
    have hu : η*lg≤δ*lg+1 := by
      have h : η≤δ+1/lg := max_le (le_add_of_nonneg_right (by positivity)) (by linarith)
      calc _ ≤ (δ+1/lg)*lg := mul_le_mul_of_nonneg_right h hlg0.le
        _ = _ := by field_simp
    change dirichletFamilyZeroCount Q σ T≤A*Real.exp (K*η*lg) at hbound
    calc
      _ ≤ A*Real.exp (K*η*lg) := hbound
      _ ≤ A*Real.exp (K*(δ*lg+1)) := by
        apply mul_le_mul_of_nonneg_left _ hA.le
        apply Real.exp_le_exp.mpr
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hu hK.le
      _ = A*Real.exp K * Real.exp (K*δ*lg) := by rw [mul_add,mul_one,← mul_assoc K δ lg,Real.exp_add]; ring
      _ ≤ _ := by
        apply mul_le_mul _ _ (Real.exp_pos _).le hC.le
        · dsimp [C]
          have : 0≤B*Real.exp (5/ε)+B := by positivity
          linarith
        · apply Real.exp_le_exp.mpr
          have hKK : K≤K' := le_max_left _ _
          gcongr
  · have hc := hCoarse Q σ T hQ hT
    change _ ≤ B*R^5 at hc
    have hpow : R^5=Real.exp (5*lg) := by
      dsimp [lg]
      rw [show 5*Real.log R=((5:ℕ):ℝ)*Real.log R by norm_num,Real.exp_nat_mul,Real.exp_log hR0]
    rw [hpow] at hc
    have hcases := lt_max_iff.mp (lt_of_not_ge hηε)
    rcases hcases with hδ'|hlg'
    · have hE : 5*lg≤K'*δ*lg := by
        have hεK : 5/ε≤K' := le_max_right _ _
        have he := (div_le_iff₀ hε).mp hεK
        nlinarith [mul_nonneg hK'.le (sub_nonneg.mpr hδ'.le)]
      have hBC : B≤C := by
        dsimp [C]
        exact le_add_of_nonneg_left (by positivity)
      exact hc.trans (mul_le_mul hBC (Real.exp_le_exp.mpr hE)
        (Real.exp_pos _).le hC.le)
    · have hlogsmall : lg≤1/ε := (le_div_iff₀ hε).mpr (by
        have := (lt_div_iff₀ hlg0).mp hlg'; nlinarith)
      have hExp : Real.exp (5*lg)≤Real.exp (5/ε) := by
        apply Real.exp_le_exp.mpr
        calc _ ≤ 5*(1/ε) := mul_le_mul_of_nonneg_left hlogsmall (by norm_num)
          _ = _ := by ring
      have hc' : dirichletFamilyZeroCount Q σ T≤B*Real.exp (5/ε) :=
        hc.trans (mul_le_mul_of_nonneg_left hExp hB.le)
      have h1 : 1≤Real.exp (K'*δ*lg) := Real.one_le_exp_iff.mpr (by positivity)
      have hBC : B*Real.exp (5/ε)≤C := by
        dsimp [C]
        have hA0 : 0≤A*Real.exp K := by positivity
        linarith
      exact hc'.trans (hBC.trans (le_mul_of_one_le_right hC.le h1))

end TruthMines.Core.NumberTheory.Analytic
