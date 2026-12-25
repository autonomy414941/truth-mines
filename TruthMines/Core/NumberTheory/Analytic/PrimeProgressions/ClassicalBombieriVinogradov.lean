module

public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.HighConductor
public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.ClassicalSiegelWalfisz

/-!
# Classical Bombieri–Vinogradov theorem

The route via conductor lowering, Vaughan's basic mean-value theorem and
classical Siegel–Walfisz is independent of the critical-line theorem. The
existing square-root individual modulus bound in CharacterSums already
implies the numerical result; no numerical improvement is claimed.

Reference: R. C. Vaughan, lecture notes on the Bombieri–Vinogradov theorem,
pp. 1, 3–6 (https://personal.science.psu.edu/rcv4/Bombieri.pdf).
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Finset ArithmeticFunction DirichletCharacter

private theorem pow_mul_exp_neg_le (k:ℕ) (c u:ℝ) (hc:0 < c) (hu:0≤u) :
    u^k*Real.exp (-c*u) ≤ (k.factorial:ℝ)/c^k := by
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h := Real.pow_div_factorial_le_exp (c*u) (by positivity) k
  calc
    _ = ((c*u)^k/k.factorial)*Real.exp (-(c*u))*(k.factorial/c^k) := by
      rw [mul_pow]
      field_simp
    _ ≤ Real.exp (c*u)*Real.exp (-(c*u))*(k.factorial/c^k) := by gcongr
    _ = _ := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

private theorem log_power_mul_rpow_le (k:ℕ) {x b:ℝ} (hx:1≤x) (hb:b < 1) :
    x^b*(Real.log x)^k ≤ ((k.factorial:ℝ)/(1-b)^k)*x := by
  have hx0 : 0 < x := by linarith
  have hc : 0 < 1-b := by linarith
  have he : x^b = x*Real.exp (-(1-b)*Real.log x) := by
    rw [Real.rpow_def_of_pos hx0]
    calc
      _ = Real.exp (Real.log x)*Real.exp (-(1-b)*Real.log x) := by rw [← Real.exp_add]; congr 1; ring
      _ = _ := by rw [Real.exp_log hx0]
  rw [he]
  calc
    _ = (Real.log x)^k*Real.exp (-(1-b)*Real.log x)*x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_mul_exp_neg_le k (1-b) (Real.log x) hc (Real.log_nonneg hx)) (by positivity)

private theorem norm_characterMangoldtError_trivial {q : ℕ} (χ : DirichletCharacter ℂ q)
    {y X : ℕ} (hy:y≤X) :
    characterMangoldtError χ y ≤ (y:ℝ)*(1+Real.log X) := by
  classical
  unfold characterMangoldtError
  have hs : ‖∑ n ∈ Ioc 0 y, χ n*(Λ n:ℂ)‖ ≤ (y:ℝ)*Real.log X := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 y, Real.log X := by
        refine norm_sum_le_of_le _ fun n hn=>?_
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
        have hn0 : 0 < n := (mem_Ioc.mp hn).1
        exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
          (vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn0)
            (by exact_mod_cast (mem_Ioc.mp hn).2.trans hy)))
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  have hp : ‖(if χ=1 then (y:ℂ) else 0)‖≤y := by split_ifs <;> simp
  calc
    _ ≤ (y:ℝ)*Real.log X+y := (norm_sub_le _ _).trans (add_le_add hs hp)
    _ = _ := by ring

private theorem residue_mangoldt_sum_le_count {q : ℕ} (hq : 0 < q)
    (a:ZMod q) {y X:ℕ} (hy:y≤X) :
    ∑ n ∈ Ioc 0 y, vonMangoldt.residueClass a n ≤
      ((X:ℝ)/q+1)*Real.log X := by
  classical
  let s := (Ioc 0 y).filter fun n : ℕ => (n:ZMod q)=a
  have heq : (∑ n ∈ Ioc 0 y, vonMangoldt.residueClass a n) =
      ∑ n ∈ s, Λ n := by
    rw [sum_filter]
    exact sum_congr rfl fun n _=>by simp [vonMangoldt.residueClass,Set.indicator_apply]
  have hc : #s ≤ X/q+1 := by
    rw [← card_range (X/q+1)]
    refine card_le_card_of_injOn (fun n=>n/q) ?_ ?_
    · intro n hn
      have hny := (mem_Ioc.mp (mem_filter.mp (show n∈s from hn)).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hny.trans hy)))
    · intro n hn m hm he
      have ha := (mem_filter.mp (show n∈s from hn)).2.trans
        ((mem_filter.mp (show m∈s from hm)).2.symm)
      have hmod : n%q=m%q := by
        have h := congrArg ZMod.val ha
        simpa only [ZMod.val_natCast] using h
      have h1 := Nat.div_add_mod n q
      have h2 := Nat.div_add_mod m q
      change n/q=m/q at he
      rw [he,hmod] at h1
      exact h1.symm.trans h2
  rw [heq]
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hc' : (#s:ℝ)≤(X:ℝ)/q+1 := by
    calc
      _ ≤ ((X/q:ℕ):ℝ)+1 := by exact_mod_cast hc
      _ ≤ _ := by
        gcongr
        exact (le_div_iff₀ hqR).mpr (by exact_mod_cast Nat.div_mul_le_self X q)
  calc
    _ ≤ ∑ n ∈ s, Real.log X := by
      refine sum_le_sum fun n hn=>vonMangoldt_le_log.trans ?_
      have h := mem_Ioc.mp (mem_filter.mp hn).1
      exact Real.log_le_log (by exact_mod_cast h.1) (by exact_mod_cast h.2.trans hy)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc' (Real.log_natCast_nonneg X)

private theorem crude_progression_mean_le (Q X:ℕ) (hQ:1≤Q)
    (y:ℕ→ℕ) (hy:∀ q, y q≤X) (a:(q:ℕ)→ZMod q) :
    (∑ q ∈ Ioc 0 Q,
      |∑ n ∈ Ioc 0 (y q), vonMangoldt.residueClass (a q) n - (y q:ℝ)/q.totient|) ≤
    (X:ℝ)*(1+Real.log Q)*(4+Real.log X)+Q*Real.log X := by
  have hterm (q:ℕ) (hq:0 < q) :
      |∑ n ∈ Ioc 0 (y q), vonMangoldt.residueClass (a q) n - (y q:ℝ)/q.totient| ≤
      ((X:ℝ)/q+1)*Real.log X+X*(q.totient:ℝ)⁻¹ := by
    have h0 : 0≤∑ n ∈ Ioc 0 (y q), vonMangoldt.residueClass (a q) n :=
      sum_nonneg fun n _=>vonMangoldt.residueClass_nonneg _ _
    have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hy0 : 0≤(y q:ℝ)/q.totient := by positivity
    calc
      _ ≤ (∑ n ∈ Ioc 0 (y q), vonMangoldt.residueClass (a q) n)+(y q:ℝ)/q.totient := by
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h0,abs_of_nonneg hy0])
      _ ≤ _ := by
        apply add_le_add (residue_mangoldt_sum_le_count hq (a q) (hy q))
        rw [div_eq_mul_inv]
        gcongr
        exact_mod_cast hy q
  have hs1 : ∑ q∈Ioc 0 Q, (q:ℝ)⁻¹≤1+Real.log Q := by
    have heq : Ioc 0 Q=Icc 1 Q := by ext q; simp only [mem_Ioc,mem_Icc]; omega
    rw [heq]
    exact Sieve.sum_inv_le_log Q hQ
  have hsφ := sum_inv_totient_le Q hQ
  calc
    _ ≤ ∑ q∈Ioc 0 Q, (((X:ℝ)/q+1)*Real.log X+X*(q.totient:ℝ)⁻¹) :=
      sum_le_sum fun q hq=>hterm q (mem_Ioc.mp hq).1
    _ = X*(∑ q∈Ioc 0 Q, (q:ℝ)⁻¹)*Real.log X+Q*Real.log X+
        X*(∑ q∈Ioc 0 Q, (q.totient:ℝ)⁻¹) := by
      simp_rw [div_eq_mul_inv,add_mul,mul_assoc]
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,← mul_sum,
        one_mul,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,← mul_sum]
    _ ≤ X*(1+Real.log Q)*Real.log X+Q*Real.log X+X*(4*(1+Real.log Q)) := by gcongr
    _ = _ := by ring

private theorem uniform_low_conductor_error (a : ℕ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (X y r : ℕ) [NeZero r]
      (χ : DirichletCharacter ℂ r), 2 ≤ X → y ≤ X →
      (2:ℝ)^(a+7) ≤ Real.log X → (r:ℝ)≤(Real.log X)^(a+6) →
      characterMangoldtError χ y ≤
      C*X*Real.exp (-κ*Real.sqrt (Real.log X)) + Real.sqrt X*(1+Real.log X) := by
  obtain ⟨κ,hκ,hsw⟩ := classical_siegel_walfisz_character_sum
  obtain ⟨C,hC,hbound⟩ := hsw ((a+7:ℕ):ℝ) (by positivity)
  refine ⟨κ/2,C,by positivity,hC,?_⟩
  intro X y r hr χ hX hy hthreshold hrange
  let U := Real.log X
  have hU : 1≤U := by
    have hpow : (1:ℝ)≤2^(a+7) := one_le_pow₀ (by norm_num)
    exact hpow.trans hthreshold
  have hU0 : 0 < U := by linarith
  have hX0 : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  by_cases hsmall : (y:ℝ)≤Real.sqrt X
  · have hs := norm_characterMangoldtError_trivial χ hy
    refine hs.trans ?_
    change _ ≤ C*X*Real.exp (-(κ/2)*Real.sqrt U)+Real.sqrt X*(1+U)
    have h : (y:ℝ)*(1+U)≤Real.sqrt X*(1+U) := by gcongr
    exact h.trans (le_add_of_nonneg_left (by positivity))
  · have hylarge : Real.sqrt X < y := lt_of_not_ge hsmall
    have hs1 : (1:ℝ)<Real.sqrt X := by
      rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast (show 1<X by omega)
    have hy1 : (1:ℝ)<y := hs1.trans hylarge
    have hy2 : (2:ℝ)≤y := by
      have hy1n : 1 < y := by exact_mod_cast hy1
      exact_mod_cast (show 2≤y by omega)
    have hy0 : (0:ℝ)<y := by linarith
    have hlogy : U/2 ≤ Real.log y := by
      have h := Real.log_le_log (Real.sqrt_pos.2 hX0) hylarge.le
      rwa [Real.log_sqrt (by positivity),← show U=Real.log X from rfl] at h
    have hrange' : (r:ℝ)≤(Real.log y)^((a+7:ℕ):ℝ) := by
      rw [Real.rpow_natCast]
      have hnum : U^(a+6)≤U^(a+6)*U/2^(a+7) := by
        apply (le_div_iff₀ (by positivity)).mpr
        gcongr
      calc
        _ ≤ U^(a+6) := hrange
        _ ≤ U^(a+6)*U/2^(a+7) := hnum
        _ = (U/2)^(a+7) := by rw [div_pow,← pow_succ U]
        _ ≤ _ := by gcongr
    have h := hbound r χ (y:ℝ) hy2 hrange'
    have hsq : Real.sqrt U/2≤Real.sqrt (Real.log y) := by
      apply Real.le_sqrt_of_sq_le
      calc
        (Real.sqrt U/2)^2=U/4 := by rw [div_pow,Real.sq_sqrt hU0.le]; norm_num
        _ ≤ _ := by linarith
    have hexp : Real.exp (-κ*Real.sqrt (Real.log y))≤Real.exp (-(κ/2)*Real.sqrt U) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hsq hκ.le]
    have hsw' : characterMangoldtError χ y≤C*(y:ℝ)*Real.exp (-κ*Real.sqrt (Real.log y)) := by
      simpa only [characterMangoldtError,Nat.floor_natCast,Complex.ofReal_natCast] using h
    refine hsw'.trans ?_
    calc
      _ ≤ C*(X:ℝ)*Real.exp (-(κ/2)*Real.sqrt U) := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

open Classical in
private theorem primitive_low_mean_le (Q R:ℕ)
    (T : (r:ℕ) → DirichletCharacter ℂ r → ℕ) (E:ℝ) (hE:0≤E)
    (hbound : ∀ r, 0 < r → r≤R → ∀ ψ, ψ.IsPrimitive →
      characterMangoldtError ψ (T r ψ) ≤ E) :
    (∑ r∈Ioc 0 Q, (r.totient:ℝ)⁻¹ *
      ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive ∧ r≤R,
        characterMangoldtError ψ (T r ψ)) ≤ R*E := by
  classical
  have hterm (r:ℕ) (hr:0 < r) :
      (r.totient:ℝ)⁻¹ *
      (∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive ∧ r≤R, characterMangoldtError ψ (T r ψ)) ≤
      if r≤R then E else 0 := by
    have : NeZero r := ⟨hr.ne'⟩
    have hφ : (0:ℝ)<r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
    by_cases hrR : r≤R
    · simp only [hrR,and_true,ite_true]
      rw [inv_mul_le_iff₀ hφ]
      calc
        _ ≤ ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive, E := by
          refine sum_le_sum fun ψ hψ=>hbound r hr hrR ψ (mem_filter.mp hψ).2
        _ ≤ ∑ _ψ : DirichletCharacter ℂ r, E :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _=>hE
        _ = _ := by
          rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    · simp [hrR]
  calc
    _ ≤ ∑ r∈Ioc 0 Q, if r≤R then E else 0 :=
      sum_le_sum fun r hr=>hterm r (mem_Ioc.mp hr).1
    _ = ∑ r∈(Ioc 0 Q).filter (fun r=>r≤R), E := (sum_filter _ _).symm
    _ ≤ ∑ r∈Ioc 0 R, E := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>hE)
      intro r hr
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]

open Classical in
private theorem low_conductor_character_mean (a:ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q X R:ℕ) (Y : (q:ℕ) → DirichletCharacter ℂ q → ℕ),
      1≤Q → Q≤X → 2≤X → (∀ q χ,Y q χ≤X) →
      (2:ℝ)^(a+7)≤Real.log X → (R:ℝ)≤(Real.log X)^(a+6) →
      (∑ q∈Ioc 0 Q, (q.totient:ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q with χ.conductor≤R, characterMangoldtError χ (Y q χ)) ≤
        C*(X:ℝ)/(Real.log X)^a + Q*(Nat.clog 2 X:ℝ)*Real.log Q := by
  classical
  obtain ⟨κ,C,hκ,hC,hu⟩ := uniform_low_conductor_error a
  let m := 2*a+7
  let F := ((2*m).factorial:ℝ)/κ^(2*m)
  let J := ((m+1).factorial:ℝ)/(1/2:ℝ)^(m+1)
  have hF : 0 < F := by positivity
  have hJ : 0 < J := by positivity
  refine ⟨8*(C*F+2*J),by positivity,?_⟩
  intro Q X R Y hQ hQX hX hY hthreshold hR
  let U := Real.log X
  let H := 1+Real.log Q
  let E := C*(X:ℝ)*Real.exp (-κ*Real.sqrt U)+Real.sqrt X*(1+U)
  have hU : 1≤U := (one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=a+7)).trans hthreshold
  have hU0 : 0 < U := by linarith
  have hH : 0≤H := by dsimp [H]; linarith [Real.log_natCast_nonneg Q]
  have hHU : H≤2*U := by
    have hl := Real.log_le_log (show (0:ℝ)<Q by exact_mod_cast (show 0 < Q by omega)) (show (Q:ℝ)≤X by exact_mod_cast hQX)
    dsimp [H,U] at *
    linarith
  have hE : 0≤E := by positivity
  obtain ⟨T,hT,hm⟩ := exists_character_mean_cutoffs Q X hQ
  have hm' :
      (∑ q∈Ioc 0 Q, (q.totient:ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q with χ.conductor≤R, characterMangoldtError χ (Y q χ)) ≤
        4*H*(∑ r∈Ioc 0 Q, (r.totient:ℝ)⁻¹ *
          ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive ∧ r≤R,
            characterMangoldtError ψ (T r ψ)) +
        Q*(Nat.clog 2 X:ℝ)*Real.log Q := by
    convert hm (fun r=>r≤R) Y hY using 1 <;> congr! 8
  have hl := primitive_low_mean_le Q R T E hE (fun r hr hrR ψ _=>by
    have : NeZero r := ⟨hr.ne'⟩
    exact hu X (T r ψ) r ψ hX (hT r ψ) hthreshold
      ((show (r:ℝ)≤R by exact_mod_cast hrR).trans hR))
  refine hm'.trans (add_le_add_left ?_ _)
  calc
    _ ≤ 4*H*(R*E) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ (8*(C*F+2*J))*(X:ℝ)/U^a := by
      apply (le_div_iff₀ (pow_pos hU0 a)).mpr
      have hp : U*U^(a+6)*U^a=U^m := by
        calc _ = U^1*U^(a+6)*U^a := by simp
          _ = _ := by rw [← pow_add,← pow_add]; congr 1; dsimp [m]; omega
      have hFE : U^m*Real.exp (-κ*Real.sqrt U)≤F := by
        have h := pow_mul_exp_neg_le (2*m) κ (Real.sqrt U) hκ (by positivity)
        rw [pow_mul,Real.sq_sqrt hU0.le] at h
        exact h
      have hJE : Real.sqrt X*U^(m+1)≤J*X := by
        rw [Real.sqrt_eq_rpow]
        simpa only [show (1:ℝ)-1/2=1/2 by norm_num] using
          (log_power_mul_rpow_le (m+1) (x:=(X:ℝ)) (b:=1/2) (by exact_mod_cast (show 1≤X by omega)) (by norm_num))
      have hpow : U^m*(1+U)≤2*U^(m+1) := by
        calc
          _ ≤ U^m*(2*U) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by rw [pow_succ U m]; ring
      calc
        _ = 4*H*R*U^a*E := by ring
        _ ≤ 4*(2*U)*U^(a+6)*U^a*E := by gcongr
        _ = 8*U^m*E := by
          calc _ = 8*(U*U^(a+6)*U^a)*E := by ring
            _ = _ := by rw [hp]
        _ = 8*(C*X*(U^m*Real.exp (-κ*Real.sqrt U))+Real.sqrt X*(U^m*(1+U))) := by dsimp [E]; ring
        _ ≤ 8*(C*X*F+Real.sqrt X*(2*U^(m+1))) := by gcongr
        _ ≤ 8*(C*X*F+2*(J*X)) := by
          rw [show Real.sqrt X*(2*U^(m+1))=2*(Real.sqrt X*U^(m+1)) by ring]
          gcongr
        _ = _ := by ring

open Classical in
private theorem progression_mean_le_low_high (Q R : ℕ) (hR:1≤R)
    (y:ℕ→ℕ) (a:(q:ℕ)→(ZMod q)ˣ) :
    (∑ q ∈ Ioc 0 Q, |∑ n∈Ioc 0 (y q), vonMangoldt.residueClass (a q:ZMod q) n -
      (y q:ℝ)/q.totient|) ≤
      (∑ q∈Ioc 0 Q, (q.totient:ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q with χ.conductor≤R, characterMangoldtError χ (y q)) +
      (∑ q∈Ioc 0 Q, (q.totient:ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q with R < χ.conductor,
          ‖∑ n∈Ioc 0 (y q), χ n*(Λ n:ℂ)‖) := by
  classical
  calc
    _ ≤ ∑ q∈Ioc 0 Q, (q.totient:ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q, characterMangoldtError χ (y q) := by
      refine sum_le_sum fun q hq=>?_
      have : NeZero q := ⟨(mem_Ioc.mp hq).1.ne'⟩
      have h := abs_sum_residueClass_sub_le_average (a q).isUnit (y q:ℝ)
      simpa only [characterMangoldtError,Nat.floor_natCast,Complex.ofReal_natCast] using h
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun q hq=>?_
      have : NeZero q := ⟨(mem_Ioc.mp hq).1.ne'⟩
      rw [← mul_add]
      congr 1
      have h := sum_filter_add_sum_filter_not
        (univ : Finset (DirichletCharacter ℂ q)) (fun χ=>χ.conductor≤R)
        (fun χ=>characterMangoldtError χ (y q))
      rw [← h]
      congr 1
      simp only [not_le]
      refine sum_congr rfl fun χ hχ=>?_
      have hne : χ≠1 := by
        rw [ne_eq,eq_one_iff_conductor_eq_one]
        have := (mem_filter.mp hχ).2
        omega
      simp [characterMangoldtError,hne]

private theorem high_conductor_bound_absorb (a Q X R:ℕ) (hQ:1≤Q) (hQX:Q≤X) (hX:2≤X)
    (hR:1≤R) (hU:1≤Real.log X)
    (hRlow:(Real.log X)^(a+6)≤2*(R:ℝ)) :
    10000*((X:ℝ)/R+(X:ℝ)^(5/6:ℝ)*(1+Real.log Q)+Q*Real.sqrt X)*
      (1+Real.log ((X:ℝ)*Q))^6 ≤
      (20000*3^6*(1+((a+7).factorial:ℝ)/(1/6:ℝ)^(a+7)))*(X:ℝ)/(Real.log X)^a +
      10000*Q*Real.sqrt X*(1+Real.log ((X:ℝ)*Q))^6 := by
  let U:=Real.log X
  let H:=1+Real.log Q
  let L:=1+Real.log ((X:ℝ)*Q)
  let J:=((a+7).factorial:ℝ)/(1/6:ℝ)^(a+7)
  have hU0 : 0 < U := by linarith
  have hR0 : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hHU : H≤2*U := by
    have hl := Real.log_le_log (show (0:ℝ) < Q by exact_mod_cast (show 0 < Q by omega))
      (show (Q:ℝ)≤X by exact_mod_cast hQX)
    dsimp [H,U] at *
    linarith
  have hLU : L≤3*U := by
    dsimp [L]
    rw [Real.log_mul (by exact_mod_cast (show X≠0 by omega)) (by exact_mod_cast (show Q≠0 by omega))]
    dsimp [H,U] at *
    linarith
  have hL : 1≤L := by
    dsimp [L]
    rw [Real.log_mul (by exact_mod_cast (show X≠0 by omega)) (by exact_mod_cast (show Q≠0 by omega))]
    linarith [Real.log_natCast_nonneg X,Real.log_natCast_nonneg Q]
  have hH : 0≤H := by dsimp [H]; linarith [Real.log_natCast_nonneg Q]
  have h1 : (X:ℝ)/R*L^6≤(2*3^6)*(X:ℝ)/U^a := by
    apply (le_div_iff₀ (pow_pos hU0 a)).mpr
    calc
      _ ≤ (X:ℝ)/R*(3*U)^6*U^a := by gcongr
      _ = 3^6*((X:ℝ)/R)*U^(a+6) := by rw [mul_pow,pow_add]; ring
      _ ≤ 3^6*((X:ℝ)/R)*(2*R) := by gcongr
      _ = _ := by field_simp
  have h2 : (X:ℝ)^(5/6:ℝ)*H*L^6≤(2*3^6)*J*X/U^a := by
    apply (le_div_iff₀ (pow_pos hU0 a)).mpr
    have hj : (X:ℝ)^(5/6:ℝ)*U^(a+7)≤J*X := by
      simpa only [show (1:ℝ)-5/6=1/6 by norm_num] using
        log_power_mul_rpow_le (a+7) (x:=(X:ℝ)) (b:=5/6)
          (by exact_mod_cast (show 1≤X by omega)) (by norm_num)
    calc
      _ ≤ (X:ℝ)^(5/6:ℝ)*(2*U)*(3*U)^6*U^a := by gcongr
      _ = (2*3^6)*((X:ℝ)^(5/6:ℝ)*U^(a+7)) := by
        rw [mul_pow,pow_add,pow_succ U 6]
        ring
      _ ≤ _ := by
        calc _ ≤ (2*3^6)*(J*X) := by gcongr
          _ = _ := by ring
  calc
    _ = 10000*((X:ℝ)/R*L^6+(X:ℝ)^(5/6:ℝ)*H*L^6+Q*Real.sqrt X*L^6) := by ring
    _ ≤ 10000*((2*3^6)*(X:ℝ)/U^a+(2*3^6)*J*X/U^a+Q*Real.sqrt X*L^6) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add h1 h2) _) (by positivity)
    _ = _ := by dsimp [U,L,J]; ring

/-- Natural-parameter form of the full classical Bombieri mean, including
moduli above the square-root scale and all choices of residue and cutoff. -/
theorem classical_bombieri_vinogradov_nat (aExp:ℕ) :
    ∃ C:ℝ, 0 < C ∧ ∀ (Q X:ℕ) (y:ℕ→ℕ) (a:(q:ℕ)→(ZMod q)ˣ),
      1≤Q → 2≤X → (∀ q, y q≤X) →
      (∑ q∈Ioc 0 Q, |∑ n∈Ioc 0 (y q), vonMangoldt.residueClass (a q:ZMod q) n -
        (y q:ℝ)/q.totient|) ≤
      C*((X:ℝ)/(Real.log X)^aExp+Q*Real.sqrt X*(1+Real.log ((X:ℝ)*Q))^6) := by
  classical
  obtain ⟨Clo,hClo,hlo⟩ := low_conductor_character_mean aExp
  let T := (2:ℝ)^(aExp+7)
  let J := ((aExp+7).factorial:ℝ)/(1/6:ℝ)^(aExp+7)
  let Cs := ((1+T)*(4+T)+T)*T^aExp
  let Cb := Clo+20000*3^6*(1+J)+10002
  have hT : 1≤T := one_le_pow₀ (by norm_num)
  have hCs : 0≤Cs := by positivity
  have hCb : 0 < Cb := by positivity
  let C := 6+Cs+Cb
  refine ⟨C,by positivity,?_⟩
  intro Q X y a hQ hX hy
  let U := Real.log X
  let H := 1+Real.log Q
  let L := 1+Real.log ((X:ℝ)*Q)
  let B := (Q:ℝ)*Real.sqrt X*L^6
  let A := (X:ℝ)/U^aExp
  have hX0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hU0 : 0 < U := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hA : 0≤A := by positivity
  have hB : 0≤B := by positivity
  have hH : 1≤H := by dsimp [H]; linarith [Real.log_natCast_nonneg Q]
  have hLdef : L=1+U+Real.log Q := by
    dsimp [L,U]
    rw [Real.log_mul (by positivity) (by exact_mod_cast (show Q≠0 by omega))]
    ring
  have hL : 1≤L := by rw [hLdef]; linarith [Real.log_natCast_nonneg Q]
  have hHL : H≤L := by rw [hLdef]; dsimp [H]; linarith
  have hUL : U≤L := by rw [hLdef]; linarith [Real.log_natCast_nonneg Q]
  have hs1 : (1:ℝ)≤Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (show 1≤X by omega)
  have hcrude := crude_progression_mean_le Q X hQ y hy (fun q=>(a q:ZMod q))
  by_cases hlarge : Real.sqrt X≤(Q:ℝ)
  · have hXX : (X:ℝ)≤Q*Real.sqrt X := by
      simpa only [Real.mul_self_sqrt (show 0≤(X:ℝ) by positivity)] using
        mul_le_mul_of_nonneg_right hlarge (Real.sqrt_nonneg X)
    have h4 : 4+U≤5*L := by linarith
    have hQ' : (Q:ℝ)≤Q*Real.sqrt X := by
      simpa using mul_le_mul_of_nonneg_left hs1 (show 0≤(Q:ℝ) by positivity)
    have hlarge' : (X:ℝ)*H*(4+U)+Q*U≤6*B := by
      calc
        _ ≤ (Q*Real.sqrt X)*L*(5*L)+(Q*Real.sqrt X)*L := by gcongr
        _ ≤ _ := by
          have hp2 := pow_le_pow_right₀ hL (by decide : 2≤6)
          have hp1 : L≤L^6 := by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1≤6)
          calc
            _ = (Q*Real.sqrt X)*(5*L^2+L) := by ring
            _ ≤ (Q*Real.sqrt X)*(6*L^6) := by
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = _ := by dsimp [B]; ring
    change _ ≤ C*(A+B)
    refine hcrude.trans (hlarge'.trans ?_)
    calc
      _ ≤ 6*(A+B) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (add_nonneg hA hB)
  · have hQX : Q≤X := by
      have hsqX : Real.sqrt X≤(X:ℝ) := by
        apply (Real.sqrt_le_iff).mpr
        have hX1 : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
        exact ⟨by positivity,by nlinarith⟩
      exact_mod_cast (le_of_lt ((lt_of_not_ge hlarge).trans_le hsqX))
    have hlogQ : Real.log Q≤U :=
      Real.log_le_log (show (0:ℝ)<Q by exact_mod_cast (show 0 < Q by omega)) (show (Q:ℝ)≤X by exact_mod_cast hQX)
    by_cases hsmall : U < T
    · have hHT : H≤1+T := by dsimp [H]; linarith
      have hsmall' : (X:ℝ)*H*(4+U)+Q*U≤Cs*A := by
        dsimp [A]
        rw [← mul_div_assoc]
        apply (le_div_iff₀ (pow_pos hU0 aExp)).mpr
        calc
          _ ≤ ((X:ℝ)*(1+T)*(4+T)+X*T)*T^aExp := by gcongr
          _ = _ := by dsimp [Cs]; ring
      change _ ≤ C*(A+B)
      refine hcrude.trans (hsmall'.trans ?_)
      calc
        _ ≤ Cs*(A+B) := by gcongr; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (add_nonneg hA hB)
    · have hUt : T≤U := le_of_not_gt hsmall
      have hU : 1≤U := hT.trans hUt
      let R := ⌊U^(aExp+6)⌋₊
      have hpower : 1≤U^(aExp+6) := one_le_pow₀ hU
      have hR : 1≤R := (Nat.le_floor_iff (by positivity)).mpr (by simpa using hpower)
      have hRhi : (R:ℝ)≤U^(aExp+6) := Nat.floor_le (by positivity)
      have hRlo : U^(aExp+6)≤2*(R:ℝ) := by
        have h := Nat.lt_floor_add_one (U^(aExp+6))
        have hR' : (1:ℝ)≤R := by exact_mod_cast hR
        change U^(aExp+6) < (R:ℝ)+1 at h
        linarith
      let Y (q:ℕ) (_χ:DirichletCharacter ℂ q) := y q
      have hl := hlo Q X R Y hQ hQX hX (fun q _=>hy q) hUt hRhi
      have hh := high_conductor_character_mean_le Q X R hQ hX hR Y (fun q _=>hy q)
      have hab := high_conductor_bound_absorb aExp Q X R hQ hQX hX hR hU hRlo
      have hcor := conductor_correction_le Q X hQ hX
      have hab' : 10000*((X:ℝ)/R+(X:ℝ)^(5/6:ℝ)*(1+Real.log Q)+Q*Real.sqrt X)*L^6 ≤
          (20000*3^6*(1+J))*(X:ℝ)/U^aExp+10000*B := by
        simpa only [B,U,J,L,mul_assoc] using hab
      have hcor' : (Q:ℝ)*(Nat.clog 2 X:ℝ)*Real.log Q≤2*B := by
        simpa only [B,L,mul_assoc] using hcor
      have hsplit := progression_mean_le_low_high Q R hR y a
      change _ ≤ C*(A+B)
      refine hsplit.trans ((add_le_add hl hh).trans ?_)
      have hCb' : Clo*A+2*B+(20000*3^6*(1+J))*A+10000*B≤Cb*(A+B) := by
        calc
          _ = (Clo+20000*3^6*(1+J))*A+10002*B := by ring
          _ ≤ Cb*A+Cb*B := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right (by dsimp [Cb]; linarith) hA
            · exact mul_le_mul_of_nonneg_right (by dsimp [Cb]; linarith [show 0≤20000*3^6*(1+J) by positivity]) hB
          _ = _ := by ring
      calc
        _ ≤ Clo*(X:ℝ)/U^aExp+2*B+
            ((20000*3^6*(1+J))*(X:ℝ)/U^aExp+10000*B) :=
          add_le_add (add_le_add_right hcor' _) hab'
        _ = Clo*A+2*B+(20000*3^6*(1+J))*A+10000*B := by dsimp [A]; ring
        _ ≤ Cb*(A+B) := hCb'
        _ ≤ _ := by dsimp [C]; gcongr; linarith

private theorem progression_floor_error_le {q:ℕ} (hq:0 < q) (a:ZMod q) {y:ℝ} (hy:0≤y) :
    |∑ n∈Ioc 0 ⌊y⌋₊, vonMangoldt.residueClass a n-y/q.totient| ≤
      |∑ n∈Ioc 0 ⌊y⌋₊, vonMangoldt.residueClass a n-(⌊y⌋₊:ℝ)/q.totient|+1 := by
  let S := ∑ n∈Ioc 0 ⌊y⌋₊, vonMangoldt.residueClass a n
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφ1 : (1:ℝ)≤q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hf := Nat.floor_le hy
  have hf' := Nat.lt_floor_add_one y
  have hd : |(⌊y⌋₊:ℝ)/q.totient-y/q.totient|≤1 := by
    rw [← sub_div,abs_div,abs_of_pos hφ,abs_of_nonpos (by linarith)]
    apply (div_le_iff₀ hφ).mpr
    linarith
  change |S-y/q.totient|≤|S-(⌊y⌋₊:ℝ)/q.totient|+1
  rw [show S-y/q.totient=(S-(⌊y⌋₊:ℝ)/q.totient)+((⌊y⌋₊:ℝ)/q.totient-y/q.totient) by ring]
  exact (abs_add_le _ _).trans (add_le_add_right hd _)

/-- **Classical Bombieri–Vinogradov mean-value theorem** (Vaughan, p. 3).
For all nonnegative real exponents A, every real x≥2 and Q≥1, the sum of
the absolute von Mangoldt residue-class errors is bounded by
C_A (x/log(x)^A + Q sqrt(x) (1+log(xQ))^6). The freely and independently
chosen real cutoffs and unit residues encode the maximal theorem. This
proof uses neither the critical-line theorem nor its consequences. -/
theorem classical_bombieri_vinogradov (A:ℝ) (hA:0≤A) :
    ∃ C:ℝ, 0 < C ∧ ∀ (Q x:ℝ) (y:ℕ→ℝ) (a:(q:ℕ)→(ZMod q)ˣ),
      1≤Q → 2≤x → (∀ q,0≤y q ∧ y q≤x) →
      (∑ q∈Ioc 0 ⌊Q⌋₊, |∑ n∈Ioc 0 ⌊y q⌋₊, vonMangoldt.residueClass (a q:ZMod q) n -
        y q/q.totient|) ≤
      C*(x/(Real.log x)^A+Q*Real.sqrt x*(1+Real.log (x*Q))^6) := by
  let k := ⌈A⌉₊
  have hk : A≤(k:ℝ) := Nat.le_ceil A
  obtain ⟨C,hC,h⟩ := classical_bombieri_vinogradov_nat k
  let K := (2:ℝ)^(k+1)
  have hK : 0 < K := by positivity
  refine ⟨C*K+C+1,by positivity,?_⟩
  intro Q x y a hQ hx hy
  let Qn := ⌊Q⌋₊
  let X := ⌊x⌋₊
  let U := Real.log X
  let V := Real.log x
  let L0 := 1+Real.log ((X:ℝ)*Qn)
  let L := 1+Real.log (x*Q)
  have hQn : 1≤Qn := (Nat.le_floor_iff (by linarith : 0≤Q)).mpr (by simpa)
  have hX : 2≤X := (Nat.le_floor_iff (by linarith : 0≤x)).mpr (by simpa)
  have hQn' : (Qn:ℝ)≤Q := Nat.floor_le (by linarith)
  have hX' : (X:ℝ)≤x := Nat.floor_le (by linarith)
  have hX2 : (2:ℝ)≤X := by exact_mod_cast hX
  have hQ1 : (1:ℝ)≤Qn := by exact_mod_cast hQn
  have hU0 : 0 < U := Real.log_pos (by linarith)
  have hV0 : 0 < V := Real.log_pos (by linarith)
  have hUlow : (1/2:ℝ)≤U := by
    have ht := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at ht
    exact ht.trans (Real.log_le_log two_pos hX2)
  have hVU : V≤2*U := by
    have hxx : x≤(X:ℝ)^2 := by
      have hf := Nat.lt_floor_add_one x
      change x < (X:ℝ)+1 at hf
      nlinarith [mul_nonneg (show 0≤(X:ℝ)-2 by linarith) (show 0≤(X:ℝ)+1 by linarith)]
    dsimp [V,U]
    have h' := Real.log_le_log (show 0 < x by linarith) hxx
    simpa only [Real.log_pow,Nat.cast_ofNat] using h'
  have hpA : V^A≤K*U^k := by
    have h1 : 1≤(2:ℝ)^k*U^k := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    have hp : V^k≤(2:ℝ)^k*U^k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hV0.le hVU k
    have hA' : V^A≤1+V^k := by
      by_cases hv : V≤1
      · exact (Real.rpow_le_one hV0.le hv hA).trans (le_add_of_nonneg_right (by positivity))
      · have h' := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hv)) hk
        rw [Real.rpow_natCast] at h'
        linarith
    calc
      _ ≤ 1+V^k := hA'
      _ ≤ (2:ℝ)^k*U^k+(2:ℝ)^k*U^k := add_le_add h1 hp
      _ = _ := by dsimp [K]; rw [pow_succ]; ring
  have hmain : (X:ℝ)/U^k≤K*x/V^A := by
    apply (div_le_div_iff₀ (pow_pos hU0 k) (Real.rpow_pos_of_pos hV0 _)).mpr
    calc
      _ ≤ x*(K*U^k) := mul_le_mul hX' hpA (by positivity) (by positivity)
      _ = _ := by ring
  have hL0 : 1≤L0 := by
    dsimp [L0]
    linarith [Real.log_nonneg (show (1:ℝ)≤(X:ℝ)*Qn by nlinarith)]
  have hLL : L0≤L := by
    dsimp [L,L0]
    have hp : (X:ℝ)*Qn≤x*Q := by gcongr
    linarith [Real.log_le_log (by positivity : (0:ℝ) < (X:ℝ)*Qn) hp]
  have hL : 1≤L := hL0.trans hLL
  have hB : (Qn:ℝ)*Real.sqrt X*L0^6≤Q*Real.sqrt x*L^6 := by gcongr
  have hB1 : (Qn:ℝ)≤Q*Real.sqrt x*L^6 := by
    have hs : (1:ℝ)≤Real.sqrt x := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    calc
      _ ≤ Q := hQn'
      _ = Q*1*1 := by ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ hL
  have hround :
      (∑ q∈Ioc 0 Qn, |∑ n∈Ioc 0 ⌊y q⌋₊, vonMangoldt.residueClass (a q:ZMod q) n -
        y q/q.totient|) ≤
      (∑ q∈Ioc 0 Qn, |∑ n∈Ioc 0 ⌊y q⌋₊, vonMangoldt.residueClass (a q:ZMod q) n -
        (⌊y q⌋₊:ℝ)/q.totient|)+Qn := by
    calc
      _ ≤ ∑ q∈Ioc 0 Qn, (|∑ n∈Ioc 0 ⌊y q⌋₊, vonMangoldt.residueClass (a q:ZMod q) n -
        (⌊y q⌋₊:ℝ)/q.totient|+1) :=
        sum_le_sum fun q hq=>progression_floor_error_le (mem_Ioc.mp hq).1 _ (hy q).1
      _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,mul_one]
  have hnat := h Qn X (fun q=>⌊y q⌋₊) a hQn hX (fun q=>Nat.floor_mono (hy q).2)
  refine hround.trans ((add_le_add_left hnat _).trans ?_)
  calc
    _ ≤ C*(K*x/V^A+Q*Real.sqrt x*L^6)+Q*Real.sqrt x*L^6 :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hmain hB) hC.le) hB1
    _ ≤ _ := by
      change _ ≤ (C*K+C+1)*(x/V^A+Q*Real.sqrt x*L^6)
      have h1 : 0≤x/V^A := by positivity
      have h2 : 0≤Q*Real.sqrt x*L^6 := by positivity
      calc
        _ = C*K*(x/V^A)+(C+1)*(Q*Real.sqrt x*L^6) := by ring
        _ ≤ (C*K+C+1)*(x/V^A)+(C*K+C+1)*(Q*Real.sqrt x*L^6) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) h1)
            (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hC.le hK.le]) h2)
        _ = _ := by ring

/-- The usual level-one-half consequence with the classical loss A+6. -/
theorem classical_bombieri_vinogradov_level (A:ℝ) (hA:0≤A) :
    ∃ C:ℝ, 0<C ∧ ∀ (Q x:ℝ) (y:ℕ→ℝ) (a:(q:ℕ)→(ZMod q)ˣ),
      1≤Q → 2≤x → Q≤Real.sqrt x/(Real.log x)^(A+6) →
      (∀ q,0≤y q ∧ y q≤x) →
      (∑ q∈Ioc 0 ⌊Q⌋₊, |∑ n∈Ioc 0 ⌊y q⌋₊, vonMangoldt.residueClass (a q:ZMod q) n -
        y q/q.totient|) ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := classical_bombieri_vinogradov A hA
  refine ⟨C*(1+(A+10)^6),by positivity,?_⟩
  intro Q x y a hQ hx hQR hy
  let U := Real.log x
  let L := 1+Real.log (x*Q)
  have hx0 : 0<x := by linarith
  have hU0 : 0<U := Real.log_pos (by linarith)
  have hU2 : (1/2:ℝ)≤U := by
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h2
    exact h2.trans (Real.log_le_log two_pos hx)
  have hlogU : -Real.log U≤U := by
    have h1 := Real.log_le_log (show (0:ℝ)<(1/2) by norm_num) hU2
    have h2 : Real.log (1/2:ℝ) = -Real.log 2 := by rw [one_div,Real.log_inv]
    rw [h2] at h1
    linarith [Real.log_le_log two_pos hx]
  have hlogQ : Real.log Q≤U/2+(A+6)*U := by
    have hq := Real.log_le_log (show 0<Q by linarith) hQR
    rw [Real.log_div (by positivity) (by positivity),Real.log_sqrt (by positivity),
      Real.log_rpow hU0] at hq
    have ht := mul_le_mul_of_nonneg_left hlogU (show 0≤A+6 by linarith)
    dsimp [U] at *
    linarith
  have hL : 0≤L := by
    dsimp [L]
    linarith [Real.log_nonneg (show 1≤x*Q by nlinarith)]
  have hLU : L≤(A+10)*U := by
    dsimp [L]
    rw [Real.log_mul hx0.ne' (by linarith : Q≠0)]
    dsimp [U] at *
    nlinarith
  have hB : Q*Real.sqrt x*L^6≤(A+10)^6*x/U^A := by
    calc
      _ ≤ (Real.sqrt x/U^(A+6))*Real.sqrt x*((A+10)*U)^6 := by gcongr
      _ = _ := by
        rw [mul_pow,Real.rpow_add hU0,show U^(6:ℝ)=U^6 by rw [← Real.rpow_natCast]; norm_num]
        have hs := Real.sq_sqrt hx0.le
        field_simp
        nlinarith
  refine (h Q x y a hQ hx hy).trans ?_
  calc
    _ ≤ C*(x/U^A+(A+10)^6*x/U^A) := by gcongr
    _ = _ := by dsimp [U]; ring

end TruthMines.Core.NumberTheory.Analytic
