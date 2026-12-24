module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.ZeroDetection
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RectangleFamily
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.MomentHolder

/-!
# The Montgomery--Ingham hybrid zero-density bound

The classical Ingham exponent for primitive Dirichlet L-functions
follows from Möbius-mollified zero detection, the hybrid large sieve,
and Montgomery's near-central fourth moment. Both types of detection
retain the exact analytic multiplicities. Balancing the Riesz length
`Y ≍ (Q²(T+1))^(3/(4−2σ))` gives the asserted exponent.

The normalization agrees with the first branch (4) of Montgomery's
Theorem 1 (the logarithmic power there is 13). The source states that
branch on the interval [1/2,4/5] for T at least 2. We give its weaker
extension through 1 and include 1 ≤ T < 2 by using T+1.
The stronger second branch (5), Huxley's later exponent, and the
density hypothesis are not claimed. The proof gives logarithmic power
7, and the literature-matching theorem with power 13 follows directly.
No claim of optimality or novelty is made.

## References

* H. L. Montgomery, *Zeros of L-functions*, Inventiones Mathematicae
  **8** (1969), 346--354, Theorem 1, equation (4),
  DOI: 10.1007/BF01404638. The Russian translation, *Matematika*
  **14** (1970), no. 5, p. 133, displays both formulae (4) and (5)
  with logarithmic power 13: <https://www.mathnet.ru/eng/mat564>.
* A. E. Ingham, *On the estimation of N(\sigma,T)*, Quarterly
  Journal of Mathematics, Oxford Series **11** (1940), 201--202, DOI: 10.1093/qmath/os-11.1.201.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter MeasureTheory Set

private theorem inghamRiesz_length_props {A:ℝ} (hA:2≤A) {Q:ℕ} {T σ:ℝ}
    (hQ:1≤Q) (hT:1≤T) (hσ1:σ≤1) :
    A≤ inghamRieszLength A Q T σ ∧
    1+Real.log (inghamRieszLength A Q T σ)≤(3+Real.log A)*inghamLog Q T := by
  let B:=inghamScale Q T
  let e:=3/(4-2*σ)
  have hB:2≤B := inghamScale_ge_two hQ hT
  have he0:0≤e := by unfold e; exact div_nonneg (by norm_num) (by linarith)
  have he2:e≤2 := by unfold e; rw [div_le_iff₀ (by linarith)]; linarith
  have hpow : 1≤B^e := Real.one_le_rpow (by linarith) he0
  refine ⟨le_mul_of_one_le_right (by linarith) hpow,?_⟩
  change 1+Real.log (A*B^e)≤(3+Real.log A)*(1+Real.log B)
  rw [Real.log_mul (by linarith) (by positivity),Real.log_rpow (by positivity)]
  nlinarith [Real.log_nonneg (show 1≤B by linarith),Real.log_nonneg (show 1≤A by linarith)]

private theorem ingham_balance {A B σ:ℝ} (hA:1≤A) (hB:1≤B) (hσ:1/2≤σ) (hσ1:σ≤1) :
    (A*B^(3/(4-2*σ)))^(2-2*σ)≤A*B^(3*(1-σ)/(2-σ)) ∧
    B*(A*B^(3/(4-2*σ)))^((2-4*σ)/3)≤B^(3*(1-σ)/(2-σ)) := by
  have hB0:0<B:=by linarith
  have hA0:0<A:=by linarith
  have he1 : (3/(4-2*σ))*(2-2*σ)=3*(1-σ)/(2-σ) := by
    field_simp [show 4-2*σ≠0 by linarith,show 2-σ≠0 by linarith]
    ring
  have he2 : (1:ℝ)+(3/(4-2*σ))*((2-4*σ)/3)=3*(1-σ)/(2-σ) := by
    field_simp [show 4-2*σ≠0 by linarith,show 2-σ≠0 by linarith]
    ring
  constructor
  · rw [Real.mul_rpow hA0.le (by positivity),← Real.rpow_mul hB0.le,he1]
    exact mul_le_mul_of_nonneg_right (by
      have h:=Real.rpow_le_rpow_of_exponent_le hA (show 2-2*σ≤1 by linarith)
      simpa using h) (by positivity)
  · rw [Real.mul_rpow hA0.le (by positivity),← Real.rpow_mul hB0.le]
    calc
      _ ≤ B*(1*B^((3/(4-2*σ))*((2-4*σ)/3))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)) (by positivity)) hB0.le
      _ = B^(1:ℝ)*B^((3/(4-2*σ))*((2-4*σ)/3)) := by rw [one_mul,Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hB0,he2]

private theorem ingham_count_from_moments {A P Cd Ch B L σ α R U Y:ℝ}
    (hA:1≤A) (hP:0<P) (hCd:0<Cd) (hCh:0<Ch) (hB:1≤B) (hL:1≤L)
    (hσ:1/2≤σ) (hσ1:σ≤1) (hα:α≤1/2) (hR:0≤R)
    (hY1:1≤Y) (hYeq:Y=A*B^(3/(4-2*σ)))
    (hmain:R≤P*L^7*Y^(2-2*σ)+(Cd*L*Y^(α-σ))*U)
    (hU4:U^4≤Ch*R*B^3*L^9) :
    R≤(2*P*A+(1+(2*Cd)^4*Ch))*B^(3*(1-σ)/(2-σ))*L^7 := by
  let H:=1+(2*Cd)^4*Ch
  have hH:1≤H := by unfold H; linarith [show 0≤(2*Cd)^4*Ch by positivity]
  have hbal : Y^(2-2*σ)≤A*B^(3*(1-σ)/(2-σ)) ∧
      B*Y^((2-4*σ)/3)≤B^(3*(1-σ)/(2-σ)) := by
    rw [hYeq]
    exact ingham_balance hA hB hσ hσ1
  let Z:=B^(3*(1-σ)/(2-σ))
  have hZ:0≤Z := by unfold Z; positivity
  by_cases hsmall:R≤2*P*L^7*Y^(2-2*σ)
  · calc
      _ ≤ _ := hsmall
      _ ≤ 2*P*L^7*(A*Z) := by
        exact mul_le_mul_of_nonneg_left hbal.1 (by positivity)
      _ ≤ (2*P*A+H)*Z*L^7 := by
        calc
          _ = (2*P*A)*Z*L^7 := by ring
          _ ≤ (2*P*A+H)*Z*L^7 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by linarith : 0≤H)) hZ)
              le_rfl (by positivity) (by positivity)
  · have hRpos:0<R := lt_of_le_of_lt (by positivity : 0≤2*P*L^7*Y^(2-2*σ)) (lt_of_not_ge hsmall)
    have hU : R≤2*Cd*L*Y^(α-σ)*U := by linarith only [hmain,lt_of_not_ge hsmall]
    have hR4 := pow_le_pow_left₀ hR hU 4
    rw [mul_pow] at hR4
    have hh := hR4.trans (mul_le_mul_of_nonneg_left hU4 (by positivity))
    have hR3 : R^3≤(2*Cd)^4*Ch*B^3*L^13*(Y^(α-σ))^4 := by
      apply le_of_mul_le_mul_of_pos_right _ hRpos
      convert hh using 1 <;> ring
    have hYpow : (Y^(α-σ))^4≤Y^(2-4*σ) := by
      rw [← Real.rpow_natCast (Y^(α-σ)) 4,← Real.rpow_mul (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le hY1
      norm_num
      linarith
    have hHpow : (2*Cd)^4*Ch≤H^3 := by
      have h : (2*Cd)^4*Ch≤H := by unfold H; linarith
      exact h.trans (by simpa using pow_le_pow_right₀ hH (by norm_num : 1≤(3:ℕ)))
    have h3 : R^3≤(H*B*L^5*Y^((2-4*σ)/3))^3 := by
      calc
        _ ≤ _ := hR3
        _ ≤ H^3*B^3*L^15*Y^(2-4*σ) := by gcongr; norm_num
        _ = _ := by
          rw [mul_pow,mul_pow,mul_pow,← Real.rpow_natCast (Y^((2-4*σ)/3)) 3,← Real.rpow_mul (by positivity)]
          rw [show ((2-4*σ)/3)*((3:ℕ):ℝ)=2-4*σ by push_cast; ring]
          ring
    have hr : R≤H*B*L^5*Y^((2-4*σ)/3) :=
      le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ)≠0) (by positivity) h3
    calc
      _ ≤ _ := hr
      _ = H*L^5*(B*Y^((2-4*σ)/3)) := by ring
      _ ≤ H*L^5*Z := mul_le_mul_of_nonneg_left hbal.2 (by positivity)
      _ ≤ (2*P*A+H)*Z*L^7 := by
        have hlpow : L^5≤L^7 := pow_le_pow_right₀ hL (by norm_num : 5≤(7:ℕ))
        calc
          _ = H*Z*L^5 := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0≤2*P*A)) hZ)
              hlpow (by positivity) (by positivity)


/-- **Montgomery--Ingham zero-density estimate with logarithmic power seven.** Uniform in the
conductor cutoff, height, and real-part cutoff. The count is the
native primitive-character family count with analytic multiplicity. -/
theorem montgomery_ingham_density_log_seven :
    ∃ C:ℝ,0<C ∧ ∀ (Q:ℕ) (σ T:ℝ),1≤Q→1≤T→1/2≤σ→σ≤1→
      dirichletFamilyZeroCount Q σ T≤
        C*((Q:ℝ)^2*(T+1))^(3*(1-σ)/(2-σ))*
          (1+Real.log ((Q:ℝ)^2*(T+1)))^7 := by
  obtain ⟨A,K,Cd,hA,hK,hCd,hdetect⟩:=exists_ingham_zero_detector
  obtain ⟨Cp,hCp,hpmean⟩:=exists_ingham_typeI_mean
  obtain ⟨Ch,hCh,hholder⟩:=exists_ingham_typeII_holder hK
  let d:=3+Real.log A
  have hd:1≤d := by unfold d; linarith [Real.log_nonneg (show 1≤A by linarith)]
  let E:=Cp*(4+d+d^2)^2*d^4
  let P:=2*Cd*E
  let H:=1+(2*Cd)^4*Ch
  have hE:0<E := by unfold E; positivity
  have hP:0<P := by unfold P; positivity
  have hH:1≤H := by unfold H; linarith [show 0≤(2*Cd)^4*Ch by positivity]
  refine ⟨2*P*A+H,by positivity,?_⟩
  intro Q σ T hQ hT hσ hσ1
  let B:=inghamScale Q T
  let L:=inghamLog Q T
  let δ:=inghamDelta Q T
  let α:=inghamAlpha Q T
  let X:=inghamMollifierLength Q T
  let Y:=inghamRieszLength A Q T σ
  let V:=K*B^3
  let R:=dirichletFamilyZeroCount Q σ T
  have hB:2≤B := inghamScale_ge_two hQ hT
  have hL:1≤L := inghamLog_ge_one hQ hT
  have hLB:L≤B := inghamLog_le_scale hQ hT
  have hX:=inghamMollifierLength_bounds hQ hT
  have hδ:=inghamDelta_bounds hQ hT
  have hδ0:0<δ := hδ.1
  have hα:=inghamAlpha_bounds hQ hT
  have hY:=inghamRiesz_length_props hA hQ hT hσ1
  have hY1:1≤Y := by linarith [hY.1]
  have hlogY:0≤Real.log Y := Real.log_nonneg hY1
  have hR:0≤R := by
    unfold R
    rw [← familyZeroWeightedSum_one]
    exact familyZeroWeightedSum_nonneg fun _ _ _ _ _ _ _=>zero_le_one
  let F (k:ℕ):=familyZeroWeightedSum Q σ T (fun q χ z=>‖mollifiedRieszTail χ X Y k z‖^2)
  let U:=familyWeightedIntegral Q σ T V (fun q χ z v=>‖inghamLValue χ α (z.im+v)*
    inghamMValue χ X α (z.im+v)‖)
  have hδinv : δ⁻¹=4*L := by unfold δ inghamDelta L; field_simp
  have hδlog : δ*(Real.log Y)^2≤d^2*L := by
    have hh : (Real.log Y)^2≤(d*L)^2 := pow_le_pow_left₀ hlogY (by linarith [hY.2]) 2
    calc
      _ ≤ δ*(d*L)^2 := mul_le_mul_of_nonneg_left hh hδ.1.le
      _ ≤ _ := by unfold δ inghamDelta; change (1/(4*L))*(d*L)^2≤d^2*L
                  field_simp
                  nlinarith [sq_nonneg d]
  have hδsum : δ⁻¹+Real.log Y+δ*(Real.log Y)^2≤(4+d+d^2)*L := by
    rw [hδinv]
    linarith [hY.2]
  have hF (k:ℕ) : F k≤E*L^7*Y^(2-2*σ) := by
    have hp:=hpmean Q X T σ δ Y hQ hT hσ hσ1 hδ.1 (by linarith [hδ.2])
      hX.2.1 hX.1 hY1 k
    change F k≤Cp*L*(δ⁻¹+Real.log Y+δ*(Real.log Y)^2)^2*(1+Real.log Y)^4*Y^(2-2*σ) at hp
    calc
      _ ≤ _ := hp
      _ ≤ Cp*L*((4+d+d^2)*L)^2*(d*L)^4*Y^(2-2*σ) := by
        have hYlog:1+Real.log Y≤d*L := hY.2
        have hδsum0:0≤δ⁻¹+Real.log Y+δ*(Real.log Y)^2 := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδsum0 hδsum 2) (mul_nonneg hCp.le (by linarith)))
          (pow_le_pow_left₀ (show 0≤1+Real.log Y by linarith) hYlog 4)
          (by positivity) (mul_nonneg (mul_nonneg hCp.le (by linarith)) (sq_nonneg _))) (by positivity)
      _ = _ := by unfold E; ring
  have hpoint (q:ℕ) (hq:q∈Finset.Icc 1 Q) [NeZero q] (χ:DirichletCharacter ℂ q)
      (hχ:χ.IsPrimitive) (z:ℂ) (hz:z∈dirichletZeroBox χ σ T) :
      1≤Cd*(‖mollifiedRieszTail χ X Y 19 z‖^2+‖mollifiedRieszTail χ X Y 20 z‖^2)+
        (Cd*L*Y^(α-σ))*(∫ v in Icc (-V) V,inghamWeight v*
          ‖inghamLValue χ α (z.im+v)*inghamMValue χ X α (z.im+v)‖) := by
    obtain ⟨hz0,hz1,hzσ,hzt,hzz⟩:=(mem_dirichletZeroBox χ).mp hz
    have hqB : (q:ℝ)≤B := (by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q:ℝ)≤Q).trans
      (inghamScale_ge_conductor hQ hT)
    have hzB : ‖z‖≤B+1 := by
      have hh:=norm_le_abs_re_add_abs_im z
      rw [abs_of_pos hz0] at hh
      linarith [inghamScale_ge_height hQ hT]
    have hαz : α-z.re≤ -(1/(4*L)) := by unfold α inghamAlpha inghamDelta; linarith
    have hdet := hdetect B L hB hL hLB q hqB χ hχ X hX.1 hX.2.2 Y hY.1 z hzB hz1 hzz
      α hα.1 hα.2.le hαz
    let J:=∫ v in Icc (-V) V,inghamWeight v*
      ‖inghamLValue χ α (z.im+v)*inghamMValue χ X α (z.im+v)‖
    have hJ0:0≤J := integral_nonneg fun v=>mul_nonneg (inghamWeight_nonneg v) (norm_nonneg _)
    have hconst:0<Cd := by linarith
    rcases hdet with hI|hII
    · have hi := (div_le_iff₀ hconst).mp hI
      linarith [show 0≤Cd*L*Y^(α-σ)*J by positivity]
    · have hII' : 1/Cd≤L*Y^(α-z.re)*J := by
        unfold J V inghamMValue
        simp only [inghamLValue_eq]
        exact hII
      have hpow : Y^(α-z.re)≤Y^(α-σ) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      have hi' : 1/Cd≤L*Y^(α-σ)*J := hII'.trans (by gcongr)
      have hi : 1≤(Cd*L*Y^(α-σ))*J := by
        have hh := (div_le_iff₀ hconst).mp hi'
        convert hh using 1
        ring
      change 1≤Cd*(‖mollifiedRieszTail χ X Y 19 z‖^2+‖mollifiedRieszTail χ X Y 20 z‖^2)+
        (Cd*L*Y^(α-σ))*J
      exact hi.trans (le_add_of_nonneg_left (by positivity))
  have hmean : R≤Cd*(F 19+F 20)+(Cd*L*Y^(α-σ))*U := by
    unfold R F U familyWeightedIntegral
    rw [← familyZeroWeightedSum_one Q σ T,← familyZeroWeightedSum_add,
      ← familyZeroWeightedSum_const_mul,← familyZeroWeightedSum_const_mul,← familyZeroWeightedSum_add]
    exact familyZeroWeightedSum_mono hpoint
  have hmain : R≤P*L^7*Y^(2-2*σ)+(Cd*L*Y^(α-σ))*U := by
    refine hmean.trans ?_
    have hh := mul_le_mul_of_nonneg_left (add_le_add (hF 19) (hF 20)) (by linarith : 0≤Cd)
    unfold P
    linarith only [hh]
  exact ingham_count_from_moments (A:=A) (P:=P) (Cd:=Cd) (Ch:=Ch) (B:=B) (L:=L)
    (σ:=σ) (α:=α) (R:=R) (U:=U) (Y:=Y) (by linarith) hP (by linarith) hCh (by linarith) hL
    hσ hσ1 hα.2.le hR hY1 rfl hmain (hholder Q σ T hQ hT)

/-- **Montgomery--Ingham zero-density theorem**, with the logarithmic
power thirteen in Montgomery (1969), Theorem 1, (4). -/
theorem montgomery_ingham_density :
    ∃ C:ℝ,0<C ∧ ∀ (Q:ℕ) (σ T:ℝ),1≤Q→1≤T→1/2≤σ→σ≤1→
      dirichletFamilyZeroCount Q σ T≤
        C*((Q:ℝ)^2*(T+1))^(3*(1-σ)/(2-σ))*
          (1+Real.log ((Q:ℝ)^2*(T+1)))^13 := by
  obtain ⟨C,hC,h⟩ := montgomery_ingham_density_log_seven
  refine ⟨C,hC,?_⟩
  intro Q σ T hQ hT hσ hσ1
  refine (h Q σ T hQ hT hσ hσ1).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (inghamLog_ge_one hQ hT) (by norm_num : 7≤(13:ℕ))) (by positivity)

end TruthMines.Core.NumberTheory.Analytic
