module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.DetectorWeights

/-!
# Prime truncation of the logarithmic moment

All omitted terms have small total absolute mass: the Poisson weights suppress small
indices and large indices, while the proper prime powers have a convergent weighted
moment. The estimates are uniform in the character and ordinate.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Filter
open scoped BigOperators Classical

/-- Harmonic Mangoldt mass below exp U, with a constant independent of the finite set. -/
theorem mangoldt_harmonic_cutoff :
    ∃ A : ℝ, 0<A ∧ ∀ U : ℝ, 1≤U → ∀ S : Finset ℕ,
      (∀ n∈S, 1≤n ∧ Real.log n≤U) →
      (∑ n ∈ S, ArithmeticFunction.vonMangoldt n/(n:ℝ))≤A*U := by
  obtain ⟨A,hA,hMoment⟩ := mangoldt_right_moment
  refine ⟨Real.exp 1*A,by positivity,?_⟩
  intro U hU S hS
  have hU0 : 0<U := by linarith
  let x := 1/U
  have hx : 0<x := by dsimp [x]; positivity
  have hx1 : x≤1 := (div_le_one hU0).mpr hU
  obtain ⟨hsum,hb⟩ := hMoment x hx hx1
  calc
    _ ≤ ∑ n ∈ S, Real.exp 1*(ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-(1+x))) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn0 : (0:ℝ)<n := by exact_mod_cast (Nat.zero_lt_one.trans_le (hS n hn).1)
      have hpow : (n:ℝ)^x≤Real.exp 1 := by
        rw [Real.rpow_def_of_pos hn0,Real.exp_le_exp]
        exact (mul_le_mul_of_nonneg_right (hS n hn).2 hx.le).trans_eq (by dsimp [x]; field_simp)
      calc
        _ = (n:ℝ)^x*(ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-(1+x))) := by
          calc _ = ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg_one,div_eq_mul_inv]
            _ = _ := by rw [mul_left_comm,← Real.rpow_add hn0,show x+(-(1+x))=-1 by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ Real.exp 1*(A/x) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((hsum.sum_le_tsum _ (fun _ _ => by positivity)).trans hb) (Real.exp_pos _).le
    _ = _ := by dsimp [x]; field_simp

private theorem smallWeightBound {η lg K : ℝ} {M k n : ℕ}
    (hη : 0<η) (hηlg : 1≤η*lg) (hK : 20*Real.exp 41≤K)
    (hM : K*η*lg≤M) (hk : M≤k) (hn : 1≤n)
    (hnX : (n:ℝ)≤Real.exp (20*lg)) :
    densityWeight η k n ≤ η*ArithmeticFunction.vonMangoldt n/(n:ℝ)*Real.exp (-40*(M:ℝ)) := by
  have hK0 : 0<K := (by positivity : 0<20*Real.exp 41).trans_le hK
  have hlg : 0<lg := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hη.le h]
  have hKηlg : 0<K*η*lg := by positivity
  have hkR : K*η*lg≤k := hM.trans (by exact_mod_cast hk)
  have hk0 : 0<k := by exact_mod_cast hKηlg.trans_le hkR
  have hlog : Real.log n≤20*lg := by
    rw [← Real.log_exp (20*lg)]
    exact Real.log_le_log (by exact_mod_cast Nat.zero_lt_one.trans_le hn) hnX
  have hratio : Real.exp 1*(η*Real.log n/(k:ℝ))≤Real.exp (-40) := by
    calc
      _ ≤ Real.exp 1*((20*η*lg)/(K*η*lg))  := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have hnum : η*Real.log n≤20*η*lg := by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hlog)]
        exact (div_le_div_of_nonneg_right hnum (show 0≤(k:ℝ) by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) hKηlg hkR)
      _ = 20*Real.exp 1/K := by field_simp
      _ ≤ _ := (div_le_iff₀ hK0).mpr (by
        calc 20*Real.exp 1 = (20*Real.exp 41)*Real.exp (-40) := by
              rw [mul_assoc,← Real.exp_add]; norm_num
          _ ≤ K*Real.exp (-40) := mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
          _ = _ := mul_comm _ _)
  unfold densityWeight
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (Real.exp 1*(η*Real.log n/(k:ℝ)))^k :=
      densityPoissonWeight_le_small k hk0 (mul_nonneg hη.le (Real.log_natCast_nonneg n))
    _ ≤ (Real.exp (-40))^k := pow_le_pow_left₀ (by positivity) hratio _
    _ ≤ _ := by rw [← Real.exp_nat_mul,Real.exp_le_exp]; have : (M:ℝ)≤k := by exact_mod_cast hk
                linarith

private theorem largeWeightBound {η lg K : ℝ} {k n : ℕ}
    (hη : 0<η) (hn : 1≤n) (hnY : Real.exp (400*K*lg)<(n:ℝ)) :
    densityWeight η k n ≤
      η*2^k*Real.exp (-100*K*η*lg) *
        (ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-(1+η/4))) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_one.trans_le hn
  have hlog : 400*K*lg≤Real.log n :=
    (Real.le_log_iff_exp_le hn0).mpr hnY.le
  have hv : 0≤η*Real.log n := mul_nonneg hη.le (Real.log_natCast_nonneg n)
  have he : Real.exp (-(η*Real.log n)/4) ≤ Real.exp (-100*K*η*lg) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hlog)]
  have hpow : Real.exp (-(η*Real.log n)/4)=(n:ℝ)^(-(η/4)) := by
    rw [Real.rpow_def_of_pos hn0]
    congr 1
    ring
  unfold densityWeight
  calc
    _ ≤ η*ArithmeticFunction.vonMangoldt n/(n:ℝ) *
        (2^k*Real.exp (-(η*Real.log n)/2)) :=
      mul_le_mul_of_nonneg_left (densityPoissonWeight_le_large k hv) (by positivity)
    _ = η*ArithmeticFunction.vonMangoldt n/(n:ℝ) *
        (2^k*Real.exp (-(η*Real.log n)/4)*Real.exp (-(η*Real.log n)/4)) := by
      rw [mul_assoc (2^k:ℝ),← Real.exp_add]; congr 3; ring
    _ ≤ η*ArithmeticFunction.vonMangoldt n/(n:ℝ) *
        (2^k*(n:ℝ)^(-(η/4))*Real.exp (-100*K*η*lg)) := by
      nth_rewrite 1 [hpow]
      gcongr
    _ = _ := by
      rw [show -(1+η/4)=(-1:ℝ)+(-(η/4)) by ring,Real.rpow_add hn0,Real.rpow_neg_one,div_eq_mul_inv]
      ring

private theorem properPowerWeightBound {η lg : ℝ} {k n : ℕ} (hη : 0<η)
    (hn : 1≤n) (hnp : ¬n.Prime) (hnX : Real.exp (20*lg)<(n:ℝ)) :
    densityWeight η k n ≤ η*Real.exp (-5*lg)*
      ((if n.Prime then 0 else ArithmeticFunction.vonMangoldt n)*(n:ℝ)^(-(3/4:ℝ))) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_one.trans_le hn
  have hlog : 20*lg≤Real.log n := (Real.le_log_iff_exp_le hn0).mpr hnX.le
  have hp : (n:ℝ)^(-(1/4:ℝ))≤Real.exp (-5*lg) := by
    rw [Real.rpow_def_of_pos hn0,Real.exp_le_exp]
    linarith
  unfold densityWeight
  simp only [hnp,ite_false]
  calc
    _ ≤ η*ArithmeticFunction.vonMangoldt n/(n:ℝ) :=
      mul_le_of_le_one_right (by positivity) (densityPoissonWeight_le_one k (by positivity))
    _ = η*ArithmeticFunction.vonMangoldt n*((n:ℝ)^(-(3/4:ℝ))*(n:ℝ)^(-(1/4:ℝ))) := by
      rw [← Real.rpow_add hn0,show -(3/4:ℝ)+ -(1/4)=-1 by norm_num,Real.rpow_neg_one,div_eq_mul_inv]
    _ ≤ _ := by
      calc _ ≤ η*ArithmeticFunction.vonMangoldt n*((n:ℝ)^(-(3/4:ℝ))*Real.exp (-5*lg)) := by gcongr
        _ = _ := by ring

/-- The prime truncation is exponentially accurate uniformly throughout the detection
block. K may be any sufficiently large absolute threshold and is shared with the
derivative detector. The omitted terms are bounded in absolute norm. -/
theorem density_prime_truncation :
    ∃ K₀ : ℝ, 40≤K₀ ∧ ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
      (K η t lg : ℝ) (M k : ℕ), K₀≤K → 0<η → η≤1/(100*K) → 1≤η*lg →
        K*η*lg≤M → (M:ℝ)≤2*K*η*lg → M≤k → k≤2*M →
        ‖densityLogDerivative χ η t k +
          densityPrimePolynomial χ η (Real.exp (20*lg)) (Real.exp (400*K*lg)) t k‖ ≤
            3*Real.exp (-20*(M:ℝ)) := by
  obtain ⟨A,hA,hRight⟩ := mangoldt_right_moment
  obtain ⟨H,hH,hHarm⟩ := mangoldt_harmonic_cutoff
  obtain ⟨P,hP,hPsum,hPbound⟩ := mangoldt_proper_power_moment
  let K₀ := max 40 (max (20*Real.exp 41) (max (20*H) (max (4*A) P)))
  have hK040 : 40≤K₀ := le_max_left _ _
  refine ⟨K₀,hK040,?_⟩
  intro N _ χ K η t lg M k hK hη hη' hηlg hM hM' hk hk'
  have hK40 := hK040.trans hK
  have hK0 : 0<K := by linarith
  have hKexp : 20*Real.exp 41≤K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKH : 20*H≤K := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hK
  have hKA : 4*A≤K := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hK
  have hKP : P≤K := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hK
  have hη1 : η≤1 := hη'.trans ((div_le_one (by positivity)).mpr (by nlinarith : 1≤100*K))
  have hlg : 1≤lg := by
    by_contra! h
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr h.le)]
  have hMR : K≤M := (le_mul_of_one_le_right hK0.le hηlg).trans_eq (by ring) |>.trans hM
  have hMexp : (M:ℝ)≤Real.exp M := by linarith [Real.add_one_le_exp (M:ℝ)]
  let X := Real.exp (20*lg)
  let Y := Real.exp (400*K*lg)
  let f := fun n : ℕ => (densityWeight η k n:ℂ)*χ (n:ZMod N)*(n:ℂ)^(-(t:ℂ)*I)
  let g := fun n : ℕ => densityPrimeCoeff η X Y k n*χ (n:ZMod N)*(n:ℂ)^(-(t:ℂ)*I)
  let sm := fun n : ℕ => if 1≤n ∧ (n:ℝ)≤X then
    η*Real.exp (-40*(M:ℝ))*(ArithmeticFunction.vonMangoldt n/(n:ℝ)) else 0
  let bg := fun n : ℕ => η*2^k*Real.exp (-100*K*η*lg)*
    (ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-(1+η/4)))
  let pp := fun n : ℕ => η*Real.exp (-5*lg)*
    ((if n.Prime then 0 else ArithmeticFunction.vonMangoldt n)*(n:ℝ)^(-(3/4:ℝ)))
  have hsm0 (n : ℕ) : 0≤sm n := by dsimp [sm]; split_ifs <;> positivity
  have hbg0 (n : ℕ) : 0≤bg n := by dsimp [bg]; positivity
  have hpp0 (n : ℕ) : 0≤pp n := by dsimp [pp]; split_ifs <;> positivity
  have hpoint (n : ℕ) : ‖f n-g n‖≤sm n+bg n+pp n := by
    by_cases hnp : n.Prime ∧ X<(n:ℝ) ∧ (n:ℝ)≤Y
    · have he : f n=g n := by simp [f,g,densityPrimeCoeff,hnp]
      rw [he,sub_self,norm_zero]
      positivity
    have hg : g n=0 := by simp [g,densityPrimeCoeff,hnp]
    rw [hg,sub_zero]
    have hnrm := densityTerm_norm_le χ hη.le t k n
    by_cases hn0 : n=0
    · subst n; simp [f]; positivity
    · have hn1 := Nat.one_le_iff_ne_zero.mpr hn0
      by_cases hnX : (n:ℝ)≤X
      · have hb := smallWeightBound hη hηlg hKexp hM hk hn1 hnX
        have he : sm n=η*ArithmeticFunction.vonMangoldt n/(n:ℝ)*Real.exp (-40*(M:ℝ)) := by
          simp [sm,hn1,hnX]; ring
        exact hnrm.trans (hb.trans (by rw [← he]; linarith [hbg0 n,hpp0 n]))
      · by_cases hnY : Y<(n:ℝ)
        · have hb := largeWeightBound (k := k) hη hn1 hnY
          exact hnrm.trans (hb.trans (by change bg n≤_; linarith [hsm0 n,hpp0 n]))
        · have hnp' : ¬n.Prime := fun h => hnp ⟨h,lt_of_not_ge hnX,le_of_not_gt hnY⟩
          have hb := properPowerWeightBound (k := k) hη hn1 hnp' (lt_of_not_ge hnX)
          exact hnrm.trans (hb.trans (by change pp n≤_; linarith [hsm0 n,hbg0 n]))
  obtain ⟨hfs,hD⟩ := densityLogDerivative_eq_tsum χ η t hη k
  have hf : Summable f := hfs
  have hgsupp (n : ℕ) (hn : n∉Finset.Icc 1 ⌈Y⌉₊) : g n=0 := by
    dsimp [g,densityPrimeCoeff]
    split_ifs with h
    · exfalso
      apply hn
      exact Finset.mem_Icc.mpr ⟨h.1.one_lt.le,by exact_mod_cast h.2.2.trans (Nat.le_ceil Y)⟩
    · simp
  have hg : Summable g := summable_of_ne_finset_zero hgsupp
  have hgEq : (∑' n,g n)=densityPrimePolynomial χ η X Y t k :=
    tsum_eq_sum hgsupp
  have hSmall (S : Finset ℕ) : (∑ n ∈ S, sm n)≤Real.exp (-20*(M:ℝ)) := by
    unfold sm
    rw [← Finset.sum_filter]
    simp_rw [← Finset.mul_sum]
    have hCut : (∑ n ∈ S.filter (fun n : ℕ => 1≤n ∧ (n:ℝ)≤X), ArithmeticFunction.vonMangoldt n/(n:ℝ))≤H*(20*lg) := by
      apply hHarm (20*lg) (by linarith)
      intro n hn
      obtain ⟨hn1,hnX⟩ := (Finset.mem_filter.mp hn).2
      exact ⟨hn1,(Real.log_le_log (by exact_mod_cast Nat.zero_lt_one.trans_le hn1) hnX).trans_eq (Real.log_exp _)⟩
    calc
      _ ≤ η*Real.exp (-40*(M:ℝ))*(H*(20*lg)) := mul_le_mul_of_nonneg_left hCut (by positivity)
      _ = (20*H*(η*lg))*Real.exp (-40*(M:ℝ)) := by ring
      _ ≤ (M:ℝ)*Real.exp (-40*(M:ℝ)) := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hKH (by positivity)).trans (by linarith)) (Real.exp_pos _).le
      _ ≤ Real.exp M*Real.exp (-40*(M:ℝ)) := mul_le_mul_of_nonneg_right hMexp (Real.exp_pos _).le
      _ ≤ Real.exp (-20*(M:ℝ)) := by rw [← Real.exp_add,Real.exp_le_exp]; linarith
  have hBig (S : Finset ℕ) : (∑ n ∈ S,bg n)≤Real.exp (-20*(M:ℝ)) := by
    obtain ⟨hsum,hb⟩ := hRight (η/4) (by positivity) (by linarith)
    unfold bg
    rw [← Finset.mul_sum]
    have h2k : (2:ℝ)^k≤Real.exp k := by rw [←mul_one (k:ℝ),Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
    calc
      _ ≤ η*2^k*Real.exp (-100*K*η*lg)*(A/(η/4)) :=
        mul_le_mul_of_nonneg_left ((hsum.sum_le_tsum _ (fun _ _ => by positivity)).trans hb) (by positivity)
      _ = (4*A)*2^k*Real.exp (-100*K*η*lg) := by field_simp
      _ ≤ Real.exp M*Real.exp k*Real.exp (-100*K*η*lg) := by gcongr; exact (hKA.trans hMR).trans hMexp
      _ ≤ Real.exp (-20*(M:ℝ)) := by
        rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
        have : (k:ℝ)≤2*M := by exact_mod_cast hk'
        linarith
  have hPowers (S : Finset ℕ) : (∑ n ∈ S,pp n)≤Real.exp (-20*(M:ℝ)) := by
    have hMlg : (M:ℝ)≤lg/50 := by
      have hηK : η*(100*K)≤1 := (le_div_iff₀ (by positivity)).mp hη'
      nlinarith [mul_nonneg (show 0≤lg by linarith) (sub_nonneg.mpr hηK),hM']
    unfold pp
    rw [← Finset.mul_sum]
    calc
      _ ≤ η*Real.exp (-5*lg)*P := mul_le_mul_of_nonneg_left
        ((hPsum.sum_le_tsum _ (fun _ _ => by split_ifs <;> positivity)).trans hPbound) (by positivity)
      _ ≤ 1*Real.exp (-5*lg)*Real.exp M := by gcongr; exact (hKP.trans hMR).trans hMexp
      _ ≤ Real.exp (-20*(M:ℝ)) := by rw [one_mul,← Real.exp_add,Real.exp_le_exp]; linarith
  have hsum (S : Finset ℕ) : (∑ n ∈ S,‖f n-g n‖)≤3*Real.exp (-20*(M:ℝ)) := by
    calc
      _ ≤ ∑ n ∈ S,(sm n+bg n+pp n) := Finset.sum_le_sum fun n _ => hpoint n
      _ = (∑ n ∈ S,sm n)+(∑ n ∈ S,bg n)+(∑ n ∈ S,pp n) := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := by linarith [hSmall S,hBig S,hPowers S]
  have hnorm := norm_tsum_le_tsum_norm (hf.sub hg).norm
  rw [hf.tsum_sub hg,hgEq] at hnorm
  rw [hD]
  have he : -(∑' n,f n)+densityPrimePolynomial χ η X Y t k =
      -((∑' n,f n)-densityPrimePolynomial χ η X Y t k) := by ring
  rw [he,norm_neg]
  exact hnorm.trans (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hsum)

end TruthMines.Core.NumberTheory.Analytic
