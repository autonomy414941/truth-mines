module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.QuantitativeDensity

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function MeasureTheory LineDeriv
open scoped BigOperators SchwartzMap Topology ContDiff NNReal ENNReal InnerProductSpace FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealFactorialBudget

private theorem double_factorial_le (n : ℕ) :
    ((n+n).factorial : ℝ) ≤ (4:ℝ)^n*(n.factorial:ℝ)^2 := by
  have hNat : (n+n).factorial ≤ (2:ℕ)^(n+n)*n.factorial*n.factorial := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial n n]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  have hR : ((n+n).factorial : ℝ) ≤ (2:ℝ)^(n+n)*(n.factorial:ℝ)*(n.factorial:ℝ) := by
    exact_mod_cast hNat
  refine hR.trans_eq ?_
  rw [pow_add, ← mul_pow]
  ring

private theorem quadruple_factorial_le (n : ℕ) :
    ((4*n).factorial : ℝ) ≤ (256:ℝ)^n*(n.factorial:ℝ)^4 := by
  rw [show 4*n = (n+n)+(n+n) by omega]
  calc
    _ ≤ (4:ℝ)^(n+n)*((n+n).factorial:ℝ)^2 := double_factorial_le (n+n)
    _ ≤ (4:ℝ)^(n+n)*((4:ℝ)^n*(n.factorial:ℝ)^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (double_factorial_le n) 2) (by positivity)
    _ = (256:ℝ)^n*(n.factorial:ℝ)^4 := by
      have h : ((4:ℝ)^n)^4 = (256:ℝ)^n := by
        rw [← pow_mul,Nat.mul_comm, pow_mul]
        norm_num
      rw [← h,pow_add,mul_pow]
      ring

private theorem degree_polynomial_factorial {n : ℕ} (hn : 1 ≤ n) (D : ℕ) :
    ((n:ℝ)+1)^(D*n) ≤ ((2*Real.exp 1)^D)^n*(n.factorial:ℝ)^D := by
  have he : (n:ℝ)^n ≤ Real.exp (n:ℝ)*(n.factorial:ℝ) :=
    (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).1
      (Real.pow_div_factorial_le_exp (n:ℝ) (Nat.cast_nonneg n) n)
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hN : ((n:ℝ)+1)^n ≤ (2*Real.exp 1)^n*(n.factorial:ℝ) := calc
    _ ≤ (2*(n:ℝ))^n := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ (2:ℝ)^n*(Real.exp (n:ℝ)*(n.factorial:ℝ)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      rw [show (n:ℝ)=(n:ℝ)*1 by ring,Real.exp_nat_mul,mul_pow]
      ring
  have hd := pow_le_pow_left₀ (by positivity : 0 ≤ ((n:ℝ)+1)^n) hN D
  have hpow : (((2*Real.exp 1)^n)^D) = ((2*Real.exp 1)^D)^n := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [← pow_mul,mul_pow,hpow,Nat.mul_comm n D] at hd
  exact hd

/-- The exact (4.5) coefficient bookkeeping absorbs a polynomial
whose degree is linear in the arity, and both enlarged factorials,
in a single factorial-growth constant. In particular no hidden
quadratic-exponential loss is introduced on the real slice. -/
theorem absorb_real_density_degree_factors {C b : ℝ} (hC : 0 ≤ C) (D n : ℕ) (hn : 1 ≤ n) :
    C^n*((n:ℝ)+1)^(D*n)*((4*n).factorial:ℝ)*((n+n).factorial:ℝ)^b ≤
      (C*(2*Real.exp 1)^D*256*(4:ℝ)^(⌈b⌉₊))^n *
        (n.factorial:ℝ)^(D+4+2*⌈b⌉₊) := by
  let e : ℕ := ⌈b⌉₊
  let f : ℝ := n.factorial
  have hF : 1 ≤ ((n+n).factorial:ℝ) := by
    exact_mod_cast (show 1 ≤ (n+n).factorial from Nat.factorial_pos _)
  have hb₀ := Real.rpow_le_rpow_of_exponent_le hF (Nat.le_ceil b)
  rw [Real.rpow_natCast] at hb₀
  have hb : ((n+n).factorial:ℝ)^b ≤ ((4:ℝ)^e)^n*(f^2)^e := by
    apply hb₀.trans
    have hP := pow_le_pow_left₀ (by positivity : 0 ≤ ((n+n).factorial:ℝ))
      (double_factorial_le n) e
    rw [mul_pow,← pow_mul,Nat.mul_comm n e,pow_mul] at hP
    exact hP
  have hD := mul_le_mul_of_nonneg_left (degree_polynomial_factorial hn D) (pow_nonneg hC n)
  have hQ := mul_le_mul hD (quadruple_factorial_le n) (by positivity) (by positivity)
  have hAll := mul_le_mul hQ hb (Real.rpow_nonneg (by positivity) _) (by positivity)
  refine hAll.trans_eq ?_
  change ((C^n*(((2*Real.exp 1)^D)^n*f^D))*((256:ℝ)^n*f^4)) *
      (((4:ℝ)^e)^n*(f^2)^e) =
    (C*(2*Real.exp 1)^D*256*(4:ℝ)^e)^n * f^(D+4+2*e)
  simp only [mul_pow,← pow_mul,pow_add]
  ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealFactorialBudget


namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

/-- Scale for the one physical radius and positive time separation. -/
def inverseGapGrowthScale (R τ : ℝ) := (1+R)/τ

private theorem W_one_le {R τ : ℝ} (hτ : 0<τ) (ht : τ≤1) (hR : 0≤R) : 1≤ inverseGapGrowthScale R τ :=
  (le_div_iff₀ hτ).2 (by linarith)

private theorem inv_le_W {R τ : ℝ} (hτ : 0<τ) (hR : 0≤R) : τ⁻¹≤ inverseGapGrowthScale R τ := by
  unfold inverseGapGrowthScale
  rw [div_eq_mul_inv]
  linarith [mul_nonneg hR (inv_nonneg.mpr hτ.le)]

private theorem max_scale {x y T : ℝ} (hT : 1≤T) (h : x≤y*T) : max 1 x≤max 1 y*T := by
  apply max_le
  · exact hT.trans (le_mul_of_one_le_left (zero_le_one.trans hT) (le_max_left _ _))
  · exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hT))

private theorem I_scale (n : ℕ) {R τ : ℝ} (hτ : 0<τ) (hR : 0≤R) :
    explicitInverseBudget n R τ ≤ explicitInverseBudget n 1 1*(inverseGapGrowthScale R τ)^2 := by
  unfold explicitInverseBudget inverseGapGrowthScale
  simp only [inv_one,one_pow,mul_one,div_eq_mul_inv,mul_pow]
  have h : 1+R ≤ (1+1)*(1+R)^2 := by nlinarith [sq_nonneg R]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by unfold inverseBudgetDegreeCoefficient; positivity))
    (by positivity)).trans_eq (by ring)

private theorem L_scale (n : ℕ) {R τ : ℝ} (hτ : 0<τ) (ht : τ≤1) (hR : 0≤R) :
    explicitAffineJetBudget n R τ ≤ explicitAffineJetBudget n 1 1*inverseGapGrowthScale R τ := by
  unfold explicitAffineJetBudget
  apply max_scale (W_one_le hτ ht hR)
  have h : (τ/16)*explicitInverseBudget n R τ = (inverseBudgetDegreeCoefficient n/16)*inverseGapGrowthScale R τ := by
    unfold explicitInverseBudget inverseGapGrowthScale
    field_simp [hτ.ne'] <;> ring
  rw [h]
  apply mul_le_mul_of_nonneg_right _ ((W_one_le hτ ht hR).trans' zero_le_one)
  unfold explicitInverseBudget
  simp only [inv_one, one_pow, mul_one]
  linarith [show 0 ≤ inverseBudgetDegreeCoefficient n by unfold inverseBudgetDegreeCoefficient; positivity]

private theorem mask_scale (n p : ℕ) {τ : ℝ} (hτ : 0<τ) (ht : τ≤1) :
    cutMaskJet n p (τ/4) ≤ cutMaskJet n p (1/4)*τ⁻¹ := by
  unfold cutMaskJet
  apply max_scale (one_le_inv_iff₀.2 ⟨hτ,ht⟩)
  apply le_of_eq
  field_simp [hτ.ne'] <;> ring

private theorem mode_nonneg (n p : ℕ) (A b : ℝ) {R τ : ℝ} (hR : 0≤R) :
    0≤physicalCutModeBudget n p A b R τ := by
  have hB : 0≤cutMaskJet n p τ := zero_le_one.trans (le_max_left _ _)
  unfold physicalCutModeBudget physicalModeBudget
  positivity

private theorem mode_scale (n p : ℕ) {A b R τ : ℝ} (hτ : 0<τ) (ht : τ≤1) (hR : 0≤R) :
    physicalCutModeBudget n p A b R (τ/4) ≤ physicalCutModeBudget n p A b 1 (1/4)*(inverseGapGrowthScale R τ)^(n*p) := by
  let D := 2*Real.pi*((n:ℝ)*4+1)
  let degreeScale := (((n+n:ℕ):ℝ)+1)
  let P := Real.sqrt (A*((n+n).factorial:ℝ)^b)
  have hD : 0≤D := by dsimp [D]; positivity
  have hW : 0≤ inverseGapGrowthScale R τ := zero_le_one.trans (W_one_le hτ ht hR)
  have hQ : 0≤degreeScale := by dsimp [degreeScale]; positivity
  have h₁ : 0≤cutMaskJet n p (τ/4)+D := add_nonneg (zero_le_one.trans (le_max_left _ _)) hD
  have h₂ : cutMaskJet n p (τ/4)+D ≤ (cutMaskJet n p (1/4)+D)*τ⁻¹ := by
    rw [add_mul]
    exact add_le_add (mask_scale n p hτ ht)
      (le_mul_of_one_le_right hD (one_le_inv_iff₀.2 ⟨hτ,ht⟩))
  have hI : degreeScale*(3*R+1)*(2*(cutMaskJet n p (τ/4)+D)) ≤
      (degreeScale*4*(2*(cutMaskJet n p (1/4)+D)))*inverseGapGrowthScale R τ := by
    have hR' : 3*R+1 ≤ 4*(1+R) := by linarith
    calc
      _ ≤ degreeScale*(4*(1+R))*(2*(cutMaskJet n p (τ/4)+D)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR' hQ) (by positivity)
      _ ≤ degreeScale*(4*(1+R))*(2*((cutMaskJet n p (1/4)+D)*τ⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (by positivity)
      _ = _ := by unfold inverseGapGrowthScale; rw [div_eq_mul_inv]; ring
  change P*(degreeScale*(3*R+1)*(2*(cutMaskJet n p (τ/4)+D)))^(n*p) ≤
    P*(degreeScale*(3*1+1)*(2*(cutMaskJet n p (1/4)+D)))^(n*p)*(inverseGapGrowthScale R τ)^(n*p)
  rw [show (3:ℝ)*1+1=4 by norm_num]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0≤degreeScale*(3*R+1)*(2*(cutMaskJet n p (τ/4)+D)) by positivity)
    hI _) (Real.sqrt_nonneg _)).trans_eq
  rw [mul_pow,← mul_assoc]

private theorem cut_scale (m n p : ℕ) {A b R τ S : ℝ} (hτ : 0<τ) (ht : τ≤1) (hR : 0≤R)
    (hS : 0≤S) : cutNumericalCoefficientWithMass m n p A b R (τ/4) S ≤
      cutNumericalCoefficientWithMass m n p A b 1 (1/4) S*(inverseGapGrowthScale R τ)^(2*((m+n)*p)) := by
  let v := inverseGapGrowthScale R τ
  have hv : 0≤v := zero_le_one.trans (W_one_le hτ ht hR)
  have hq : 0≤(1+((τ/4)/4)⁻¹) := by positivity
  have hq' : 1+((τ/4)/4)⁻¹ ≤ (1+(((1:ℝ)/4)/4)⁻¹)*v := by
    have he : ((τ/4)/4)⁻¹ = 16*τ⁻¹ := by field_simp [hτ.ne']; ring
    rw [he]
    norm_num
    have h1 : 1≤v := W_one_le hτ ht hR
    have h2 : τ⁻¹≤v := inv_le_W hτ hR
    linarith
  unfold cutNumericalCoefficientWithMass
  have hm := mode_scale m p (A := A) (b := b) hτ ht hR
  have hn := mode_scale n p (A := A) (b := b) hτ ht hR
  have hmn := mul_le_mul hm hn (mode_nonneg _ _ _ _ hR)
    (mul_nonneg (mode_nonneg _ _ _ _ zero_le_one) (pow_nonneg hv _))
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hq' ((m+n)*p))
    (pow_nonneg hS ((m+n)*4))
  have hbase : 0≤(physicalCutModeBudget m p A b 1 (1/4)*v^(m*p))*(physicalCutModeBudget n p A b 1 (1/4)*v^(n*p)) :=
    mul_nonneg (mul_nonneg (mode_nonneg _ _ _ _ zero_le_one) (pow_nonneg hv _))
      (mul_nonneg (mode_nonneg _ _ _ _ zero_le_one) (pow_nonneg hv _))
  apply (mul_le_mul hmn hs (mul_nonneg (pow_nonneg hq _) (pow_nonneg hS _)) hbase).trans_eq
  change ((physicalCutModeBudget m p A b 1 (1/4)*v^(m*p))*(physicalCutModeBudget n p A b 1 (1/4)*v^(n*p))) *
    ((((1+(((1:ℝ)/4)/4)⁻¹)*v)^((m+n)*p))*S^((m+n)*4)) = _
  rw [mul_pow]
  have h : v^(m*p)*v^(n*p)*v^((m+n)*p) = v^(2*((m+n)*p)) := by
    rw [← pow_add,← pow_add]
    congr 1
    ring
  change _ = _ * v^(2*((m+n)*p))
  rw [← h]
  ring

private theorem ceil_scale (N p : ℕ) {A b R τ S : ℝ} (hτ : 0<τ) (ht : τ≤1) (hR : 0≤R)
    (hS : 0≤S) : degreeCutCeilingWithMass N p A b R (τ/4) S ≤
      degreeCutCeilingWithMass N p A b 1 (1/4) S*(inverseGapGrowthScale R τ)^(4*N*p) := by
  unfold degreeCutCeilingWithMass
  simp_rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  apply Finset.sum_le_sum
  intro n hn
  have h1 := Finset.mem_range_succ_iff.mp hm
  have h2 := Finset.mem_range_succ_iff.mp hn
  have hp : 2*((m+n)*p) ≤ 4*N*p := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hc : 0≤cutNumericalCoefficientWithMass m n p A b 1 (1/4) S := by
    unfold cutNumericalCoefficientWithMass
    have ha := mode_nonneg m p A b (τ := 1/4) zero_le_one
    have hb := mode_nonneg n p A b (τ := 1/4) zero_le_one
    positivity
  exact (cut_scale m n p hτ ht hR hS).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (W_one_le hτ ht hR) hp) hc)

private theorem pack_scale (N p : ℕ) {x y v : ℝ} (hx : 0≤x) (hv : 0≤v)
    (h : x≤y*v) : packedJetCoefficient N p x ≤ packedJetCoefficient N p y*v^(N*p+2*(N*4)) := by
  let j := N*p+2*(N*4)
  let c := 1+((((N*4:ℕ):ℝ)+1)/(2*Real.pi))^j
  have hc : 0≤c := by dsimp [c]; positivity
  have h₂ : 2*x ≤ (2*y)*v := by nlinarith
  have h0 := pow_le_pow_left₀ (mul_nonneg zero_le_two hx) h₂ j
  change (2*x)^j*c ≤ (2*y)^j*c*v^j
  calc
    _ ≤ ((2*y)*v)^j*c := mul_le_mul_of_nonneg_right h0 hc
    _ = _ := by rw [mul_pow]; ring

/-- All physical-coordinate growth in the actual real estimate is a
single power inverseGapGrowthScale^((5p+16)N). The remaining factors depend only on degree
and the original linear-growth parameters. -/
theorem budget_geometry (N p : ℕ) {A b R τ S G : ℝ} (hτ : 0<τ) (ht : τ≤1) (hR : 0≤R)
    (hS : 0≤S) (hG : 0≤G) :
    explicitRealDensityBudgetWithMass N p A b R τ S G ≤
      explicitRealDensityBudgetWithMass N p A b 1 1 S G*(inverseGapGrowthScale R τ)^((5*p+16)*N) := by
  let v := inverseGapGrowthScale R τ
  have hv : 0≤v := zero_le_one.trans (W_one_le hτ ht hR)
  have hI0 : 0≤explicitInverseBudget N R τ := by unfold explicitInverseBudget inverseBudgetDegreeCoefficient; positivity
  have hI := pow_le_pow_left₀ hI0 (I_scale N hτ hR) (N*4)
  rw [mul_pow,← pow_mul] at hI
  have hL0 : 0≤explicitAffineJetBudget N R τ := zero_le_one.trans (le_max_left _ _)
  have hL := pack_scale N p hL0 hv (L_scale N hτ ht hR)
  have hC := ceil_scale N p (A := A) (b := b) hτ ht hR hS
  have hc0 (x s : ℝ) (hx : 0≤x) (hs : 0<s) : 0≤degreeCutCeilingWithMass N p A b x s S := by
    unfold degreeCutCeilingWithMass
    apply Finset.sum_nonneg
    intro m _
    apply Finset.sum_nonneg
    intro n _
    unfold cutNumericalCoefficientWithMass
    have ha := mode_nonneg m p A b (τ := s) hx
    have hb := mode_nonneg n p A b (τ := s) hx
    positivity
  have hP : 0≤packedJetCoefficient N p (explicitAffineJetBudget N R τ) := by unfold packedJetCoefficient; positivity
  have hQ := mul_le_mul hC hL hP
    (mul_nonneg (hc0 1 (1/4) zero_le_one (by norm_num)) (pow_nonneg hv _))
  unfold explicitRealDensityBudgetWithMass
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hI (by positivity))
    (mul_le_mul_of_nonneg_right hQ hG)
    (mul_nonneg (mul_nonneg (hc0 R (τ/4) hR (by positivity)) hP) hG)
    (by unfold explicitInverseBudget inverseBudgetDegreeCoefficient; positivity)).trans_eq
  have hpow : v^(2*(N*4))*v^(4*N*p)*v^(N*p+2*(N*4)) = v^((5*p+16)*N) := by
    rw [← pow_add,← pow_add]
    congr 1
    ring
  change _ = _ * v^((5*p+16)*N)
  rw [← hpow]
  ring

def degreeScale (N : ℕ) : ℝ := (N:ℝ)+1

private theorem one_le_Q (N : ℕ) : 1 ≤ degreeScale N := by unfold degreeScale; exact le_add_of_nonneg_left (Nat.cast_nonneg N)

private theorem c_one {p : ℕ} {c : ℝ}
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) : 1 ≤ c := by
  have hc : (1:ℝ) ≤ (10^9:ℝ)*((p:ℝ)+1) := by
    have hp : (0:ℝ) ≤ p := by positivity
    nlinarith
  exact (hc.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.exp_pos 1).le))).trans hC

private theorem positive_scale {K c q : ℝ} (hK : K ≤ c)
    (hc : 1 ≤ c) (hq : 0 ≤ q) {d : ℕ} (hd : 1 ≤ d) :
    K*q^d ≤ (c*q)^d := by
  rw [mul_pow]
  have h := (show c^1 ≤ c^d from pow_le_pow_right₀ hc hd)
  rw [pow_one] at h
  exact mul_le_mul_of_nonneg_right (hK.trans h) (pow_nonneg hq _)

private theorem base_mode_poly {N m : ℕ} (hm : m ≤ N) (p : ℕ) :
    (17:ℝ)*((((m+m:ℕ):ℝ)+1)*(3*1+1)*(2*(cutMaskJet m p (1/4)+2*Real.pi*((m:ℝ)*4+1)))) ≤
      (10^8:ℝ)*((p:ℝ)+1)*(degreeScale N)^4 := by
  let q := degreeScale N
  have hq : 1 ≤ q := one_le_Q N
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hp : 1 ≤ (p:ℝ)+1 := one_le_Q p
  have hmR : (m:ℝ) ≤ (N:ℝ) := by exact_mod_cast hm
  have hm4 : ((m*4:ℕ):ℝ) ≤ 4*q := by push_cast; dsimp [q,degreeScale]; linarith
  have hm4' : ((m*4:ℕ):ℝ)+1 ≤ 4*q := by push_cast; dsimp [q,degreeScale]; linarith
  have hm2 : ((m+m:ℕ):ℝ)+1 ≤ 2*q := by push_cast; dsimp [q,degreeScale]; linarith
  have hmp : (((m+m)*p:ℕ):ℝ)+1 ≤ 2*((p:ℝ)+1)*q := by
    push_cast
    dsimp [q,degreeScale]
    nlinarith [mul_nonneg (sub_nonneg.mpr hmR) (show (0:ℝ) ≤ p by positivity)]
  have hmask : cutMaskJet m p (1/4) ≤ 16384*((p:ℝ)+1)*q^3 := by
    unfold cutMaskJet
    apply max_le
    · have hpow := one_le_pow₀ (n := 3) hq
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hpow)]
    · calc
        _ = 512 * ((m*4:ℕ):ℝ) * (((m*4:ℕ):ℝ)+1) * ((((m+m)*p:ℕ):ℝ)+1) := by ring
        _ ≤ 512 * (4*q) * (4*q) * (2*((p:ℝ)+1)*q) := by gcongr
        _ = _ := by ring
  have hphase : 2*Real.pi*((m:ℝ)*4+1) ≤ 32*q := by
    calc
      _ ≤ 2*4*(4*q) := by
        have hpi := Real.pi_lt_four.le
        have hm' : (m:ℝ)*4+1 ≤ 4*q := by dsimp [q,degreeScale]; linarith
        gcongr
      _ = _ := by ring
  have hl : (32:ℝ)*q ≤ 32*((p:ℝ)+1)*q^3 := by
    have hq' : q^1 ≤ q^3 := pow_le_pow_right₀ hq (by decide)
    rw [pow_one] at hq'
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hq'.trans (le_mul_of_one_le_left (pow_nonneg hq0 3) hp)) (show (0:ℝ)≤32 by norm_num)
  have he : cutMaskJet m p (1/4)+2*Real.pi*((m:ℝ)*4+1) ≤ 16416*((p:ℝ)+1)*q^3 :=
    (add_le_add hmask (hphase.trans hl)).trans_eq (by ring)
  have hMask0 : 0 ≤ cutMaskJet m p (1/4) := zero_le_one.trans (le_max_left _ _)
  calc
    _ ≤ 17*((2*q)*4*(2*(16416*((p:ℝ)+1)*q^3))) := by
      norm_num only [mul_one,show (3:ℝ)+1=4 by norm_num]
      gcongr
    _ = (4465152:ℝ)*((p:ℝ)+1)*q^4 := by ring
    _ ≤ _ := by gcongr <;> norm_num

private theorem mode_plus_regulator {N m p : ℕ} (hm : m ≤ N) {A b c : ℝ}
    (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) :
    physicalCutModeBudget m p A b 1 (1/4) * (17:ℝ)^(m*p) ≤
      Real.sqrt (A*(((N+N).factorial:ℝ)^b)) * (c*degreeScale N)^(4*(m*p)) := by
  have hc := c_one hC
  have hq : 0≤degreeScale N := zero_le_one.trans (one_le_Q N)
  have hC' : (10^8:ℝ)*((p:ℝ)+1) ≤ c := by
    apply le_trans _ hC
    have he : (1:ℝ) ≤ 1+Real.exp 1 := le_add_of_nonneg_right (Real.exp_pos 1).le
    have hp : (0:ℝ) ≤ (p:ℝ)+1 := by positivity
    calc
      _ ≤ (10^9:ℝ)*((p:ℝ)+1) := by gcongr <;> norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) he
  let B : ℝ := (((m+m:ℕ):ℝ)+1)*(3*1+1)*(2*(cutMaskJet m p (1/4)+2*Real.pi*((m:ℝ)*4+1)))
  have hMask : 0 ≤ cutMaskJet m p (1/4) := zero_le_one.trans (le_max_left _ _)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hpoly : 17*B ≤ (c*degreeScale N)^4 :=
    (base_mode_poly hm p).trans (positive_scale hC' hc hq (by decide))
  have hfac : ((m+m).factorial:ℝ) ≤ ((N+N).factorial:ℝ) := by
    have hf : Monotone Nat.factorial := monotone_nat_of_le_succ (fun n => by
      rw [Nat.factorial_succ]
      exact calc
        n.factorial = 1*n.factorial := by simp
        _ ≤ (n+1)*n.factorial := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le n)))
    exact_mod_cast hf (Nat.add_le_add hm hm)
  have hsqrt : Real.sqrt (A * ((m + m).factorial:ℝ)^b) ≤
      Real.sqrt (A * ((N + N).factorial:ℝ)^b) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hfac hb) hA
  unfold physicalCutModeBudget physicalModeBudget
  change Real.sqrt (A * ((m + m).factorial:ℝ)^b) * B^(m*p) * 17^(m*p) ≤ _
  rw [mul_assoc,← mul_pow, mul_comm B]
  have hpow := pow_le_pow_left₀ (show 0≤17*B by positivity) hpoly (m*p)
  rw [← pow_mul] at hpow
  exact mul_le_mul hsqrt hpow (by positivity) (by positivity)

private theorem ceil_at_one_poly (N p : ℕ) {A b S c : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hS : 0 ≤ S) (hSc : S ≤ c)
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) :
    degreeCutCeilingWithMass N p A b 1 (1/4) S ≤
      (A*(((N+N).factorial:ℝ)^b))*(c*degreeScale N)^(8*N*p+8*N+2) := by
  let X := c*degreeScale N
  let D := A*(((N+N).factorial:ℝ)^b)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hc := c_one hC
  have hq := one_le_Q N
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le hc hq
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hSX : S ≤ X := hSc.trans (le_mul_of_one_le_right (zero_le_one.trans hc) hq)
  have hQX : degreeScale N ≤ X := le_mul_of_one_le_left (zero_le_one.trans hq) hc
  have hcut (m n : ℕ) (hm : m ≤ N) (hn : n ≤ N) : cutNumericalCoefficientWithMass m n p A b 1 (1/4) S ≤
      D*X^(8*N*p+8*N) := by
    let a := physicalCutModeBudget m p A b 1 (1/4)
    let b' := physicalCutModeBudget n p A b 1 (1/4)
    have ha : 0 ≤ a := mode_nonneg m p A b zero_le_one
    have hb' : 0 ≤ b' := mode_nonneg n p A b zero_le_one
    have hx := mode_plus_regulator hm hA hb hC
    have hy := mode_plus_regulator hn hA hb hC
    change a * 17^(m*p) ≤ Real.sqrt D*X^(4*(m*p)) at hx
    change b' * 17^(n*p) ≤ Real.sqrt D*X^(4*(n*p)) at hy
    have hbound : 4*(m*p)+4*(n*p)+(m+n)*4 ≤ 8*N*p+8*N := by
      calc
        _ = (m+n)*(4*p+4) := by ring
        _ ≤ (N+N)*(4*p+4) := Nat.mul_le_mul_right _ (Nat.add_le_add hm hn)
        _ = _ := by ring
    calc
      _ = ((a*17^(m*p))*(b'*17^(n*p)))*S^((m+n)*4) := by
        unfold cutNumericalCoefficientWithMass
        rw [Nat.add_mul,pow_add]
        norm_num
        ring
      _ ≤ ((Real.sqrt D*X^(4*(m*p)))*(Real.sqrt D*X^(4*(n*p))))*X^((m+n)*4) := by
        apply mul_le_mul (mul_le_mul hx hy (by positivity) (by positivity))
          (pow_le_pow_left₀ hS hSX _) (by positivity) (by positivity)
      _ = D*X^(4*(m*p)+4*(n*p)+(m+n)*4) := by
        rw [pow_add,pow_add]
        calc
          _ = (Real.sqrt D)^2*(X^(4*(m*p))*X^(4*(n*p))*X^((m+n)*4)) := by ring
          _ = _ := by rw [Real.sq_sqrt hD]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hbound) hD
  unfold degreeCutCeilingWithMass
  calc
    _ ≤ ∑ _m ∈ Finset.range (N+1), ∑ _n ∈ Finset.range (N+1), D*X^(8*N*p+8*N) := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro n hn
      exact hcut m n (Finset.mem_range_succ_iff.mp hm) (Finset.mem_range_succ_iff.mp hn)
    _ = (degreeScale N)^2*(D*X^(8*N*p+8*N)) := by
      simp [degreeScale,nsmul_eq_mul]
      ring
    _ ≤ X^2*(D*X^(8*N*p+8*N)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hq) hQX 2) (by positivity)
    _ = _ := by rw [pow_add]; ring

private theorem const_upper {p : ℕ} {c : ℝ}
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) : (10^9:ℝ) ≤ c := by
  have hp := one_le_Q p
  have he : (1:ℝ) ≤ 1+Real.exp 1 := le_add_of_nonneg_right (Real.exp_pos 1).le
  exact (le_mul_of_one_le_right (show (0:ℝ) ≤ 10^9 by norm_num) hp).trans
    ((le_mul_of_one_le_right (by positivity) he).trans hC)

private theorem exp_const_upper {p : ℕ} {c : ℝ}
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) :
    (10^9:ℝ)*Real.exp 1 ≤ c := by
  apply le_trans _ hC
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (le_add_of_nonneg_left (show (0:ℝ)≤1 by norm_num)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_Q p))

private theorem base_I_poly (N : ℕ) :
    explicitInverseBudget N 1 1 ≤ (21000000:ℝ)*(degreeScale N)^3 := by
  have h : ((N*4:ℕ):ℝ)+1 ≤ 4*degreeScale N := by push_cast; unfold degreeScale; linarith
  unfold explicitInverseBudget inverseBudgetDegreeCoefficient
  simp only [inv_one,one_pow,mul_one]
  calc
    _ ≤ (163840:ℝ)*(4*degreeScale N)^3*(1+1) := by gcongr
    _ = (20971520:ℝ)*(degreeScale N)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (zero_le_one.trans (one_le_Q N)) _)

private theorem base_I_at_one_bound (N p : ℕ) {c : ℝ}
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) : explicitInverseBudget N 1 1 ≤ (c*degreeScale N)^3 :=
  (base_I_poly N).trans (positive_scale ((show (21000000:ℝ)≤10^9 by norm_num).trans
    (const_upper hC)) (c_one hC) (zero_le_one.trans (one_le_Q N)) (by decide))

private theorem base_jet_at_one_bound (N p : ℕ) {c : ℝ}
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) :
    packedJetCoefficient N p (explicitAffineJetBudget N 1 1) ≤ (c*degreeScale N)^(4*(N*p+2*(N*4))+1) := by
  let X := c*degreeScale N
  let d := N*p+2*(N*4)
  have hc := c_one hC
  have hq := one_le_Q N
  have hx : 1 ≤ X := one_le_mul_of_one_le_of_one_le hc hq
  have hX0 : 0 ≤ X := zero_le_one.trans hx
  have hc2 : (2:ℝ) ≤ c := (by norm_num : (2:ℝ) ≤ 10^9).trans (const_upper hC)
  have h2 : (2:ℝ) ≤ X := hc2.trans (le_mul_of_one_le_right (zero_le_one.trans hc) hq)
  have h2' : (2:ℝ)≤X^3 := h2.trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ hx (show 1≤3 by decide) : X^1≤X^3))
  have hI : explicitInverseBudget N 1 1 ≤ X^3 := base_I_at_one_bound N p hC
  have hI0 : 0≤explicitInverseBudget N 1 1 := by unfold explicitInverseBudget inverseBudgetDegreeCoefficient; positivity
  have hL : 2*explicitAffineJetBudget N 1 1 ≤ X^3 := by
    unfold explicitAffineJetBudget
    by_cases h : (1:ℝ)/16*explicitInverseBudget N 1 1 ≤ 1
    · simpa only [max_eq_left h,mul_one] using h2'
    · rw [max_eq_right (le_of_not_ge h)]
      exact (show (2:ℝ)*(1/16*explicitInverseBudget N 1 1) ≤ explicitInverseBudget N 1 1 by nlinarith).trans hI
  let J : ℝ := (((N*4:ℕ):ℝ)+1)/(2*Real.pi)
  have hJ0 : 0 ≤ J := by dsimp [J]; positivity
  have hJQ : J ≤ 4*degreeScale N := by
    dsimp only [J]
    apply (div_le_iff₀ (by positivity)).2
    have hK : ((N*4:ℕ):ℝ)+1 ≤ 4*degreeScale N := by push_cast; unfold degreeScale; linarith
    have hpi : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    exact hK.trans (le_mul_of_one_le_right (by unfold degreeScale; positivity) hpi)
  have hJ : J ≤ X := hJQ.trans (mul_le_mul_of_nonneg_right
    ((by norm_num : (4:ℝ) ≤ 10^9).trans (const_upper hC)) (zero_le_one.trans hq))
  have hG : 1+J^d ≤ X^(d+1) := by
    calc
      _ ≤ X^d+X^d := add_le_add (one_le_pow₀ hx) (pow_le_pow_left₀ hJ0 hJ _)
      _ = X^d*2 := by ring
      _ ≤ X^d*X := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [pow_succ]
  have hL0 : 0 ≤ explicitAffineJetBudget N 1 1 := zero_le_one.trans (le_max_left _ _)
  unfold packedJetCoefficient
  change (2*explicitAffineJetBudget N 1 1)^d * (1+J^d) ≤ X^(4*d+1)
  calc
    _ ≤ (X^3)^d * X^(d+1) := mul_le_mul (pow_le_pow_left₀ (by positivity) hL _)
      hG (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

private theorem seedFactor_poly (N p : ℕ) {c S : ℝ} (hS : 0≤S) (hSc : S ≤ c)
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) :
    seedDegreeFactor N p S ≤ (c*degreeScale N)^((7*p+84)*N+1) := by
  let X := c*degreeScale N
  let d := N*4
  let s := N*p+2*d
  let t := s+2*d
  let q := degreeScale N
  let b : ℝ := 10*((d:ℝ)+1)
  let J : ℝ := max 1 (((d:ℝ)+2)/(2*Real.pi))
  let L : ℝ := J*max 1 (b*Real.exp 1)
  have hq := one_le_Q N
  have hq0 := zero_le_one.trans hq
  have hc := c_one hC
  have hc' := const_upper hC
  have hce := exp_const_upper hC
  have hx : 1 ≤ X := one_le_mul_of_one_le_of_one_le hc hq
  have hx0 := zero_le_one.trans hx
  have hdc : (d:ℝ)+2 ≤ 4*q := by dsimp [d,q,degreeScale]; push_cast; linarith
  have hb : b ≤ 40*q := by dsimp only [b]; linarith
  have hpi : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hJ1 : J ≤ 4*q := by
    apply max_le
    · linarith
    · exact (div_le_iff₀ (by positivity)).2 (hdc.trans (le_mul_of_one_le_right (by positivity) hpi))
  have hE : (1:ℝ) ≤ Real.exp 1 := (Real.one_le_exp_iff).2 zero_le_one
  have hL1 : max 1 (b*Real.exp 1) ≤ 40*Real.exp 1*q := by
    apply max_le
    · calc
        _ ≤ Real.exp 1 := hE
        _ ≤ 40*Real.exp 1 := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hq
    · exact (mul_le_mul_of_nonneg_right hb (Real.exp_pos 1).le).trans_eq (by ring)
  have hL0 : 0 ≤ L := by dsimp [L,J]; positivity
  have hL : L ≤ X^2 := by
    have hJ0 : 0 ≤ J := zero_le_one.trans (le_max_left _ _)
    calc
      _ ≤ (4*q)*(40*Real.exp 1*q) := mul_le_mul hJ1 hL1
        (zero_le_one.trans (le_max_left _ _)) (by positivity)
      _ = 160*Real.exp 1*q^2 := by ring
      _ ≤ _ := positive_scale (hce.trans' (by
        exact mul_le_mul_of_nonneg_right (show (160:ℝ)≤10^9 by norm_num) (Real.exp_pos 1).le))
        hc hq0 (by decide)
  have hAπ : 1+2*Real.pi ≤ (9:ℝ) := by linarith [Real.pi_lt_four]
  have hfac : ((d:ℝ)+1)*(2*b)*(1+2*Real.pi) ≤ X^2 := by
    have h1 : (d:ℝ)+1 ≤ 4*q := by linarith
    calc
      _ ≤ (4*q)*(2*(40*q))*9 := by gcongr <;> dsimp [b] <;> positivity
      _ = 2880*q^2 := by ring
      _ ≤ _ := positive_scale ((show (2880:ℝ)≤10^9 by norm_num).trans hc') hc hq0 (by decide)
  have hst : (t:ℝ)+s+1 ≤ X := by
    have hP : 2*(p:ℝ)+25 ≤ c := by
      have hCp : (10^9:ℝ)*((p:ℝ)+1) ≤ c :=
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.exp_pos 1).le)).trans hC
      linarith [show (0:ℝ)≤p by positivity]
    calc
      _ ≤ (2*(p:ℝ)+25)*q := by
        dsimp [t,s,d,q,degreeScale]
        push_cast
        nlinarith [show 0 ≤ (p:ℝ) by positivity, show 0 ≤ (N:ℝ) by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_right hP hq0
  have hE' : Real.exp 1 ≤ X := by
    apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans hc) hq)
    linarith [Real.exp_pos 1]
  have hS' : S ≤ X := hSc.trans (le_mul_of_one_le_right (zero_le_one.trans hc) hq)
  have hexp : Real.exp ((s:ℝ)+1) ≤ X^(s+1) := by
    have he : Real.exp ((s:ℝ)+1) = (Real.exp 1)^(s+1) := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring
    rw [he]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hE' _
  have hb0 : 0≤b := by dsimp [b]; positivity
  change (((d:ℝ)+1)*(2*b)*(1+2*Real.pi))^s * Real.exp ((s:ℝ)+1) *
    (((t:ℝ)+s+1)^(s+t)*L^t)*S^d ≤ _
  calc
    _ ≤ (X^2)^s*X^(s+1)*(X^(s+t)*(X^2)^t)*X^d := by
      gcongr <;> positivity
    _ = _ := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
      congr 1
      dsimp [d,s,t]
      ring


private theorem checked_raw_relative_bound (N p : ℕ) (hN : 1≤N) {A b R τ S c H : ℝ}
    (hA : 0≤A) (hAc : A≤c) (hb : 0≤b) (hS : 0≤S) (hSc : S≤c)
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c)
    (hτ : 0<τ) (ht : τ≤1) (hR : 0≤R) (hH : 1≤H) (hW : inverseGapGrowthScale R τ≤degreeScale N*H) :
    explicitRealDensityBudgetWithMass N p A b R τ S (seedDegreeFactor N p S) ≤
      (c^((24*p+157)))^N*(degreeScale N)^((24*p+157)*N)*
        ((4*N).factorial:ℝ)*((N+N).factorial:ℝ)^b*H^((5*p+16)*N) := by
  let X := c*degreeScale N
  let g := (5*p+16)*N
  let u := 8*N*p+8*N+2
  let v := 4*(N*p+2*(N*4))+1
  let z := (7*p+84)*N+1
  let e := 3*(N*4)+u+v+z
  let d := 24*p+157
  let fac := ((N*4).factorial:ℝ)*((N+N).factorial:ℝ)^b
  have hq := one_le_Q N
  have hc := c_one hC
  have hX : 1≤X := one_le_mul_of_one_le_of_one_le hc hq
  have hX0 := zero_le_one.trans hX
  have hH0 := zero_le_one.trans hH
  have hIp : 0≤explicitInverseBudget N 1 1 := by unfold explicitInverseBudget inverseBudgetDegreeCoefficient; positivity
  have hL : 0≤explicitAffineJetBudget N 1 1 := zero_le_one.trans (le_max_left _ _)
  have hP : 0≤packedJetCoefficient N p (explicitAffineJetBudget N 1 1) := by unfold packedJetCoefficient; positivity
  have hI := base_I_at_one_bound N p hC
  have hp := base_jet_at_one_bound N p hC
  have he := ceil_at_one_poly N p hA hb hS hSc hC
  have hG : 0≤seedDegreeFactor N p S := by unfold seedDegreeFactor explicitSeedFactorWithMass; positivity
  have hG' := seedFactor_poly N p hS hSc hC
  have hB₀ : 0≤degreeCutCeilingWithMass N p A b 1 (1/4) S := by
    unfold degreeCutCeilingWithMass
    apply Finset.sum_nonneg
    intro m _
    apply Finset.sum_nonneg
    intro n _
    have hm := mode_nonneg m p A b (τ := 1/4) zero_le_one
    have hn := mode_nonneg n p A b (τ := 1/4) zero_le_one
    unfold cutNumericalCoefficientWithMass
    positivity
  have hFac : 0 ≤ fac := by dsimp [fac]; positivity
  have hB : explicitRealDensityBudgetWithMass N p A b 1 1 S (seedDegreeFactor N p S) ≤ A*fac*X^e := by
    unfold explicitRealDensityBudgetWithMass
    calc
      _ ≤ (((N*4).factorial:ℝ)*(X^3)^(N*4)) *
          ((A*(((N+N).factorial:ℝ)^b)*X^u)*X^v*X^z) := by
        gcongr <;> positivity
      _ = _ := by
        dsimp only [e,fac]
        rw [← pow_mul,pow_add,pow_add,pow_add]
        ring
  have hqX : degreeScale N≤X := le_mul_of_one_le_left (zero_le_one.trans hq) hc
  have hW' : inverseGapGrowthScale R τ≤X*H := hW.trans (mul_le_mul_of_nonneg_right hqX hH0)
  have hWp : 0≤ inverseGapGrowthScale R τ := zero_le_one.trans (W_one_le hτ ht hR)
  have hA' : A≤X := hAc.trans (le_mul_of_one_le_right (zero_le_one.trans hc) hq)
  have E : e+g+1≤d*N := by
    have he' : e+g+1=(24*p+152)*N+5 := by dsimp only [e,g,u,v,z]; ring
    rw [he']
    dsimp only [d]
    have h : 5≤5*N := by simpa only [mul_one] using Nat.mul_le_mul_left 5 hN
    calc
      _ ≤ (24*p+152)*N+5*N := Nat.add_le_add_left h _
      _ = _ := by ring
  calc
    _ ≤ explicitRealDensityBudgetWithMass N p A b 1 1 S (seedDegreeFactor N p S)*(inverseGapGrowthScale R τ)^g :=
      budget_geometry N p hτ ht hR hS hG
    _ ≤ A*fac*X^e*(X*H)^g :=
      mul_le_mul hB (pow_le_pow_left₀ hWp hW' _) (by positivity) (by positivity)
    _ = A*fac*X^(e+g)*H^g := by rw [mul_pow,pow_add]; ring
    _ ≤ X*fac*X^(e+g)*H^g := by gcongr
    _ = fac*X^(e+g+1)*H^g := by rw [pow_succ]; ring
    _ ≤ fac*X^(d*N)*H^g := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX E) hFac)
        (pow_nonneg hH0 _)
    _ = _ := by
      change fac*(c*degreeScale N)^(d*N)*H^g =
        (c^d)^N*(degreeScale N)^(d*N)*((4*N).factorial:ℝ)*((N+N).factorial:ℝ)^b*H^g
      dsimp only [fac]
      rw [mul_pow,pow_mul c,show N*4=4*N by omega]
      ring

/-- The verified native real (4.5) coefficient, after the exact
one-dimensional lattice mass factorization. The degree in physical
geometry is linear and the coefficient is only factorial in degree. -/
theorem raw_budget_factorial_relative (p : ℕ) {A b S : ℝ} (hA : 0≤A) (hb : 0≤b) (hS : 0≤S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ {R τ H : ℝ},
      0<τ → τ≤1 → 0≤R → 1≤H → inverseGapGrowthScale R τ≤degreeScale N*H →
      explicitRealDensityBudgetWithMass N p A b R τ S (seedDegreeFactor N p S) ≤
        C^N*(N.factorial:ℝ)^(24*p+157+4+2*⌈b⌉₊)*H^((5*p+16)*N) := by
  let c := (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1)+A+S+1
  let d := 24*p+157
  let C := c^d*(2*Real.exp 1)^d*256*(4:ℝ)^(⌈b⌉₊)
  have hc' : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c := by dsimp [c]; linarith
  have hc := c_one hc'
  have hcA : A≤c := by dsimp [c]; linarith [show (0:ℝ)≤(10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) by positivity]
  have hcS : S≤c := by dsimp [c]; linarith [show (0:ℝ)≤(10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) by positivity]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro N hN R τ H hτ ht hR hH hW
  apply (checked_raw_relative_bound N p hN hA hcA hb hS hcS hc' hτ ht hR hH hW).trans
  exact mul_le_mul_of_nonneg_right
    (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealFactorialBudget.absorb_real_density_degree_factors (C := c^d) (b := b)
      (by positivity) d N hN) (pow_nonneg (zero_le_one.trans hH) _)


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealGeometryArithmetic
