module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.Overlap
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.FamilyWeights
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.PolynomialMean

/-!
# The type-I zero-count contribution

One-sided rectangular means allow simultaneous evaluation at variable
real parts. The hybrid mean-square and harmonic divisor-square
estimate bound the resulting family sum with no maximal prefix or
separation loss.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter MeasureTheory Set Finset
open scoped Classical

private noncomputable def tailDerivativeCoeff (X:ℕ) (Y:ℝ) (k j n:ℕ) : ℂ :=
  inghamTailCoeff X Y k n*(-(Real.log n:ℂ))^j

private noncomputable def polyRectangleSum (Q N:ℕ) (σ T δ:ℝ) (a:ℕ→ℂ) : ℝ :=
  ∑ q∈Finset.Icc 1 Q,∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,
    ∫ x in Icc σ (1+δ),∫ t in Icc (-T) (T+δ),
      ‖inghamPolynomial χ N a ((x:ℂ)+(t:ℂ)*I)‖^2

private theorem exists_tail_rectangle_mean :
    ∃ C:ℝ,0<C ∧ ∀ (Q X:ℕ) (T σ δ Y:ℝ),1≤Q→1≤T→1/2≤σ→σ≤1→0<δ→δ≤1→
      (Q:ℝ)^2*(T+1)≤X→1≤Y→∀ k j:ℕ,
      polyRectangleSum Q ⌊Y⌋₊ σ T δ (tailDerivativeCoeff X Y k j)≤
      C*(1+Real.log Y)^4*Y^(2-2*σ)*(Real.log Y)^(2*j) := by
  obtain ⟨C,hC,hmean⟩:=exists_ingham_polynomial_mean
  refine ⟨8*C,by positivity,?_⟩
  intro Q X T σ δ Y hQ hT hσ hσ1 hδ hδ1 hX hY k j
  let B:ℝ:=(Q:ℝ)^2*(T+1)
  let a:=tailDerivativeCoeff X Y k j
  let N:=⌊Y⌋₊
  let F (q:ℕ) (χ:DirichletCharacter ℂ q) (x:ℝ) :=
    ∫ t in Icc (-T) (T+δ),‖inghamPolynomial χ N a ((x:ℂ)+(t:ℂ)*I)‖^2
  let G (x:ℝ) := ∑ q∈Finset.Icc 1 Q,∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,F q χ x
  have hFi (q:ℕ) (χ:DirichletCharacter ℂ q) : IntegrableOn (F q χ) (Icc σ (1+δ)) :=
    ingham_integrable_rectangle_section _ (continuous_inghamPolynomial χ N a) _ _ _ _
  have hGi : IntegrableOn G (Icc σ (1+δ)) := integrable_finsetSum _ fun q _=>
    integrable_finsetSum _ fun χ _=>hFi q χ
  let D:=4*C*(1+Real.log Y)^4*Y^(2-2*σ)*(Real.log Y)^(2*j)
  have hD:0≤D := by unfold D; positivity [Real.log_nonneg hY]
  have hB:1≤B := by
    have hQr : (1:ℝ)≤Q := by exact_mod_cast hQ
    unfold B; nlinarith
  have hG (x:ℝ) (hx:x∈Icc σ (1+δ)) : G x≤D := by
    calc
      _ ≤ ∑ q∈Finset.Icc 1 Q,∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Icc (-(T+1)) (T+1),‖inghamPolynomial χ N a ((x:ℂ)+(t:ℂ)*I)‖^2 := by
        refine sum_le_sum fun q _=>sum_le_sum fun χ _=>?_
        unfold F
        have hi : IntegrableOn (fun t:ℝ=>‖inghamPolynomial χ N a ((x:ℂ)+(t:ℂ)*I)‖^2)
            (Icc (-(T+1)) (T+1)) := by
          have hf:=continuous_inghamPolynomial χ N a
          exact (by fun_prop : Continuous fun t:ℝ=>‖inghamPolynomial χ N a ((x:ℂ)+(t:ℂ)*I)‖^2).continuousOn.integrableOn_Icc
        exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun _=>sq_nonneg _)
          (Icc_subset_Icc (by linarith : -(T+1)≤ -T) (by linarith : T+δ≤T+1)).eventuallySubset
      _ ≤ C*(∑ n∈Icc 1 N,((n:ℝ)+B)*‖a n‖^2*(n:ℝ)^(-2*x)) :=
        hmean N Q hQ (T+1) (by linarith) a x
      _ ≤ D := by
        have hE := ingham_tail_energy (X:=X) (B:=B) (Y:=Y) hB hX hY hσ hσ1 (Set.mem_Icc.mp hx).1 k j
        exact (mul_le_mul_of_nonneg_left hE hC.le).trans_eq (by unfold D; ring)
  have hmono := setIntegral_mono_on hGi
    (integrableOn_const (by simp : volume (Icc σ (1+δ)) ≠ ⊤)) measurableSet_Icc hG
  have hconst : (∫ _x in Icc σ (1+δ),D)= (1+δ-σ)*D := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : σ≤1+δ),
      intervalIntegral.integral_const,smul_eq_mul]
  rw [hconst] at hmono
  have he : (∫ x in Icc σ (1+δ),G x)=polyRectangleSum Q N σ T δ a := by
    unfold G polyRectangleSum
    rw [integral_finsetSum _ (fun q _=>integrable_finsetSum _ fun χ _=>hFi q χ)]
    apply sum_congr rfl
    intro q _
    rw [integral_finsetSum _ (fun χ _=>hFi q χ)]
  rw [he] at hmono
  exact hmono.trans (by
    calc
      _ ≤ 2*D := mul_le_mul_of_nonneg_right (by linarith) hD
      _ = _ := by unfold D; ring)

/-- Mean-square evaluation of the two detector polynomials at the
actual zeros, counted with their analytic orders. -/
theorem exists_ingham_typeI_mean :
    ∃ C:ℝ,0<C ∧ ∀ (Q X:ℕ) (T σ δ Y:ℝ),1≤Q→1≤T→1/2≤σ→σ≤1→0<δ→δ≤1→
      (Q:ℝ)^2*(T+1)≤X→1≤X→1≤Y→∀ k:ℕ,
      familyZeroWeightedSum Q σ T (fun _q χ z=>‖mollifiedRieszTail χ X Y k z‖^2)≤
      C*(1+Real.log ((Q:ℝ)^2*(T+1)))*(δ⁻¹+Real.log Y+δ*(Real.log Y)^2)^2*
        (1+Real.log Y)^4*Y^(2-2*σ) := by
  obtain ⟨C₁,hC₁,hrect⟩ := exists_tail_rectangle_mean
  obtain ⟨C₂,hC₂,hlocal⟩ := exists_ingham_local_count
  refine ⟨8*C₁*C₂,by positivity,?_⟩
  intro Q X T σ δ Y hQ hT hσ hσ1 hδ hδ1 hX hX1 hY k
  let B:ℝ:=(Q:ℝ)^2*(T+1)
  let L:=1+Real.log B
  have hB:1≤B := by
    have hQr : (1:ℝ)≤Q := by exact_mod_cast hQ
    unfold B; nlinarith
  have hL:1≤L := by unfold L; linarith [Real.log_nonneg hB]
  let a (j:ℕ) := tailDerivativeCoeff X Y k j
  let N:=⌊Y⌋₊
  let F (q:ℕ) (χ:DirichletCharacter ℂ q) (j:ℕ) := inghamPolynomial χ N (a j)
  have hder (q:ℕ) (χ:DirichletCharacter ℂ q) (j:ℕ) (z:ℂ) :
      HasDerivAt (F q χ j) (F q χ (j+1) z) z := by
    have h:=hasDerivAt_inghamPolynomial χ N (a j) z
    convert h using 1
    unfold F inghamPolynomial a tailDerivativeCoeff
    apply sum_congr rfl
    intro n _
    rw [pow_succ]
    ring
  have hcont (q:ℕ) (χ:DirichletCharacter ℂ q) (j:ℕ) : Continuous (F q χ j) :=
    continuous_inghamPolynomial χ N (a j)
  let R (q:ℕ) (χ:DirichletCharacter ℂ q) (j:ℕ) :=
    ∫ x in Icc σ (1+δ),∫ t in Icc (-T) (T+δ),‖F q χ j ((x:ℂ)+(t:ℂ)*I)‖^2
  have hchar (q:ℕ) (hq:q∈Finset.Icc 1 Q) (χ:DirichletCharacter ℂ q) (hχ:χ.IsPrimitive) :
      zeroWeightedSum χ σ T (fun z=>‖mollifiedRieszTail χ X Y k z‖^2)≤
        (C₂*L)*((4/δ^2)*R q χ 0+8*R q χ 1+(4*δ^2)*R q χ 2) := by
    let : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
    let S:=dirichletZeroBox χ σ T
    let m (z:ℂ):ℝ := analyticOrderNatAt (poleFreeLFunction χ) z
    have hp (z:ℂ) : F q χ 0 z=mollifiedRieszTail χ X Y k z := by
      rw [mollifiedRieszTail_eq_polynomial χ hX1]
      unfold F a tailDerivativeCoeff N
      simp
    have hW (t:ℝ) (ht:|t|≤T+1) :
        (∑ z∈S with |z.im-t|≤1,m z)≤C₂*L :=
      hlocal Q T hQ hT q (Finset.mem_Icc.mp hq).2 χ hχ σ t ht S (Finset.Subset.rfl)
    have hsum (j:ℕ) := weighted_rectangle_means_le χ hδ hδ1 S (Finset.Subset.rfl)
      hW (F q χ j) (hcont q χ j)
    rw [zeroWeightedSum_eq]
    calc
      _ ≤ ∑ z∈S,m z*((4/δ^2)*inghamRectangleNormSquare (F q χ 0) z.re z.im δ+
          8*inghamRectangleNormSquare (F q χ 1) z.re z.im δ+
          (4*δ^2)*inghamRectangleNormSquare (F q χ 2) z.re z.im δ) := by
        refine sum_le_sum fun z _=>mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h := ingham_norm_sq_rectangle_le_integral (hder q χ 0) (hder q χ 1) (hcont q χ 2) z.re z.im hδ
        simpa only [Complex.re_add_im, hp, Nat.zero_add, Nat.reduceAdd] using h
      _ = (4/δ^2)*(∑ z∈S,m z*inghamRectangleNormSquare (F q χ 0) z.re z.im δ)+
          8*(∑ z∈S,m z*inghamRectangleNormSquare (F q χ 1) z.re z.im δ)+
          (4*δ^2)*(∑ z∈S,m z*inghamRectangleNormSquare (F q χ 2) z.re z.im δ) := by
        simp_rw [mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun _ _=>by ring
      _ ≤ (4/δ^2)*(C₂*L*R q χ 0)+8*(C₂*L*R q χ 1)+(4*δ^2)*(C₂*L*R q χ 2) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hsum 0) (by positivity))
          (mul_le_mul_of_nonneg_left (hsum 1) (by norm_num)))
          (mul_le_mul_of_nonneg_left (hsum 2) (by positivity))
      _ = _ := by ring
  have hsum := sum_le_sum (s:=Finset.Icc 1 Q) (fun q hq=>sum_le_sum
    (s:=Finset.univ.filter (fun χ:DirichletCharacter ℂ q=>χ.IsPrimitive))
    (fun χ hχ=>hchar q hq χ (mem_filter.mp hχ).2))
  have hrect' (j:ℕ) : (∑ q∈Finset.Icc 1 Q,∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,R q χ j)≤
      C₁*(1+Real.log Y)^4*Y^(2-2*σ)*(Real.log Y)^(2*j) :=
    hrect Q X T σ δ Y hQ hT hσ hσ1 hδ hδ1 hX hY k j
  have hsum' : familyZeroWeightedSum Q σ T (fun _q χ z=>‖mollifiedRieszTail χ X Y k z‖^2)≤
      (C₂*L)*((4/δ^2)*polyRectangleSum Q N σ T δ (a 0)+
        8*polyRectangleSum Q N σ T δ (a 1)+
        (4*δ^2)*polyRectangleSum Q N σ T δ (a 2)) := by
    refine hsum.trans_eq ?_
    unfold polyRectangleSum R F
    simp_rw [mul_sum,← sum_add_distrib]
    simp_rw [Finset.mul_sum]
  have h0:=hrect' 0
  have h1:=hrect' 1
  have h2:=hrect' 2
  norm_num at h0 h1 h2
  let M:=C₁*(1+Real.log Y)^4*Y^(2-2*σ)
  have hM:0≤M := by unfold M; positivity
  have hlog : 0≤Real.log Y := Real.log_nonneg hY
  calc
    _ ≤ _ := hsum'
    _ ≤ (C₂*L)*((4/δ^2)*M+8*(M*(Real.log Y)^2)+(4*δ^2)*(M*(Real.log Y)^4)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
          (mul_le_mul_of_nonneg_left h1 (by norm_num)))
        (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
    _ = (C₂*L)*M*4*(δ⁻¹+δ*(Real.log Y)^2)^2 := by field_simp; ring
    _ ≤ _ := by
      have hp : 0≤δ⁻¹+δ*(Real.log Y)^2 := by positivity
      have hpp : (δ⁻¹+δ*(Real.log Y)^2)^2≤(δ⁻¹+Real.log Y+δ*(Real.log Y)^2)^2 :=
        pow_le_pow_left₀ hp (by linarith) 2
      calc
        _ ≤ (C₂*L)*M*8*(δ⁻¹+Real.log Y+δ*(Real.log Y)^2)^2 := by
          exact mul_le_mul (by nlinarith [show 0≤(C₂*L)*M by positivity]) hpp (by positivity) (by positivity)
        _ = _ := by unfold L M B; ring

end TruthMines.Core.NumberTheory.Analytic
