module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.Regulator
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealDensity
public import Mathlib.Analysis.MeanInequalities

/-! Quantitative all-arity reflected cut estimates and the genuine real-stage polynomial budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex
open scoped Topology BigOperators NNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

theorem block_AMGM {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u/(p:ℝ))^p * (v/(q:ℝ))^q ≤ ((u+v)/((p+q:ℕ):ℝ))^(p+q) := by
  let r : ℝ := (p+q:ℕ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  let a : ℝ := u / p
  let b : ℝ := v / q
  have ha : 0 ≤ a := div_nonneg hu hp'.le
  have hb : 0 ≤ b := div_nonneg hv hq'.le
  have hw : (p:ℝ)/r + (q:ℝ)/r = 1 := by
    rw [← add_div]
    change ((p:ℝ)+(q:ℝ))/r = 1
    simpa only [r, Nat.cast_add] using div_self hr.ne'
  have h := Real.geom_mean_le_arith_mean2_weighted
    (div_nonneg hp'.le hr.le) (div_nonneg hq'.le hr.le) ha hb hw
  change a^((p:ℝ)/r)*b^((q:ℝ)/r) ≤ (p:ℝ)/r*a+(q:ℝ)/r*b at h
  have h1 := pow_le_pow_left₀ (show 0 ≤ a^((p:ℝ)/r)*b^((q:ℝ)/r) by positivity) h (p+q)
  have hpa : (a^((p:ℝ)/r))^(p+q) = a^p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    change a ^ (((p:ℝ)/r)*r) = a^p
    rw [div_mul_cancel₀ _ hr.ne', Real.rpow_natCast]
  have hqb : (b^((q:ℝ)/r))^(p+q) = b^q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
    change b ^ (((q:ℝ)/r)*r) = b^q
    rw [div_mul_cancel₀ _ hr.ne', Real.rpow_natCast]
  have he : (p:ℝ)/r*a+(q:ℝ)/r*b = (u+v)/r := by
    dsimp [a,b]
    field_simp [hp'.ne', hq'.ne', hr.ne']
  rwa [mul_pow, hpa, hqb, he] at h1
def regulator (k : ℕ) (e : ℝ) := (k:ℝ)⁻¹+e⁻¹

/-- Both actual mixed complex denominators from OS II (6.24–26).
The real parts encode the two reflected diagonal Schwinger arguments. -/
theorem packet_normalization {p q k : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hk : p+q=2*k) {X Y e : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 < e)
    (S : ℂ) (hS : X+Y=2*S.re) :
    (X/(p:ℝ)*regulator p e)^p * (Y/(q:ℝ)*regulator q e)^q ≤
      (‖S/(k:ℂ)‖*regulator k e)^(2*k) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hk₀ : 0 < k := by omega
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk₀
  have hkx : ((p+q:ℕ):ℝ) = 2*(k:ℝ) := by exact_mod_cast hk
  have hden : (X+Y)/((p+q:ℕ):ℝ) ≤ ‖S/(k:ℂ)‖ := by
    rw [hS,hkx,norm_div,RCLike.norm_natCast]
    refine (show (2*S.re)/(2*(k:ℝ)) = S.re/(k:ℝ) by field_simp).le.trans ?_
    exact div_le_div_of_nonneg_right (Complex.re_le_norm S) hk'.le
  have hu : (X/(p:ℝ))^p * (Y/(q:ℝ))^q ≤ ‖S/(k:ℂ)‖^(2*k) := by
    refine (block_AMGM hp hq hX hY).trans ?_
    rw [← hk]
    exact pow_le_pow_left₀ (div_nonneg (add_nonneg hX hY) (Nat.cast_nonneg _)) hden _
  let A : ℝ := 1+(p:ℝ)/e
  let B : ℝ := 1+(q:ℝ)/e
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ep : A/(p:ℝ) = regulator p e := by
    dsimp [A,regulator]
    field_simp [hp'.ne',he.ne']
  have eq : B/(q:ℝ) = regulator q e := by
    dsimp [B,regulator]
    field_simp [hq'.ne',he.ne']
  have ew : (A+B)/((p+q:ℕ):ℝ) = regulator k e := by
    have hsum : (p:ℝ)+(q:ℝ)=2*(k:ℝ) := by simpa only [Nat.cast_add] using hkx
    dsimp [A,B,regulator]
    rw [hkx]
    field_simp [he.ne',hk'.ne']
    nlinarith [congrArg (fun w : ℝ => w*(k:ℝ)) hsum]
  have hr := block_AMGM hp hq hA hB
  rw [ep,eq,ew,hk] at hr
  calc
    _ = ((X/(p:ℝ))^p * (Y/(q:ℝ))^q) * ((regulator p e)^p*(regulator q e)^q) := by rw [mul_pow,mul_pow]; ring
    _ ≤ ‖S/(k:ℂ)‖^(2*k)*(regulator k e)^(2*k) :=
      mul_le_mul hu hr (by unfold regulator; positivity) (by positivity)
    _ = _ := by rw [mul_pow]

def stageEnvelope (A : ℝ) (B k N : ℕ) :=
  A^k*(k:ℝ)^(B*k)*(2:ℝ)^(B*k*N)

/-- The induction cost of replacing two diagonal bounds by their geometric
mean is exactly one angular step, with only a linear exponent cost in k. -/
theorem stage_geometric_mean {A : ℝ} (hA : 0 ≤ A) (B N : ℕ)
    {p q k : ℕ} (hk : p+q=2*k) :
    stageEnvelope A B p N * stageEnvelope A B q N ≤ (stageEnvelope A B k (N+1))^2 := by
  have hp : (p:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show p ≤ 2*k by omega)
  have hq : (q:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show q ≤ 2*k by omega)
  let Z : ℝ := 2*(k:ℝ)
  have hp' : (p:ℝ)^(B*p) ≤ Z^(B*p) := pow_le_pow_left₀ (Nat.cast_nonneg _) hp _
  have hq' : (q:ℝ)^(B*q) ≤ Z^(B*q) := pow_le_pow_left₀ (Nat.cast_nonneg _) hq _
  have e₁ : B*p+B*q=2*(B*k) := by rw [← mul_add,hk]; ring
  have eN : B*p*N+B*q*N=2*(B*k*N) := by rw [← add_mul,e₁]; ring
  calc
    _ = (A^p*A^q)*((p:ℝ)^(B*p)*(q:ℝ)^(B*q)) * ((2:ℝ)^(B*p*N)*(2:ℝ)^(B*q*N)) :=
      by unfold stageEnvelope; ring
    _ ≤ (A^p*A^q)*(Z^(B*p)*Z^(B*q)) * ((2:ℝ)^(B*p*N)*(2:ℝ)^(B*q*N)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul hp' hq' (by positivity) (by dsimp [Z]; positivity))
        (by positivity)
    _ = _ := by
      rw [← pow_add,← pow_add,← pow_add,hk,e₁,eN]
      dsimp [Z,stageEnvelope]
      simp only [mul_pow, ← pow_mul]
      have hc : (B*k*(N+1))*2 = 2*(B*k) + 2*(B*k*N) := by ring
      rw [hc,pow_add]
      rw [Nat.mul_comm k 2, Nat.mul_comm (B*k) 2]
      ring
/-- The reflected Hilbert contraction supplies the mixed-cut estimate in
the actual common-regulator geometry. Old diagonal bounds and the actual
two independent order weights give the next normalized stage. -/
theorem reflected_cut_stage {H : Type*} [NormedAddCommGroup H]
    (w : ℂ) (u v : H) (hc : ‖w‖ ≤ ‖u‖*‖v‖) {p q k : ℕ} (hp : 0 < p) (hq : 0 < q) (hk : p+q=2*k)
    {A X Y e R : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 < e) (hR : 0 ≤ R)
    (B N t : ℕ) (S : ℂ) (hS : X+Y=2*S.re)
    (hu : ‖u‖^2 ≤ stageEnvelope A B p N * (X/(p:ℝ)*regulator p e * R)^(p*t))
    (hv : ‖v‖^2 ≤ stageEnvelope A B q N * (Y/(q:ℝ)*regulator q e * R)^(q*t)) :
    ‖w‖ ≤
      stageEnvelope A B k (N+1) * (‖S/(k:ℂ)‖*regulator k e * R)^(k*t) := by
  let d₁ := X/(p:ℝ)*regulator p e * R
  let d₂ := Y/(q:ℝ)*regulator q e * R
  let D := ‖S/(k:ℂ)‖*regulator k e * R
  have hd₁ : 0 ≤ d₁ := by dsimp [d₁,regulator]; positivity
  have hd₂ : 0 ≤ d₂ := by dsimp [d₂,regulator]; positivity
  have hD : 0 ≤ D := by dsimp [D,regulator]; positivity
  have h₁ : d₁^p*d₂^q ≤ D^(2*k) := by
    dsimp [d₁,d₂,D]
    rw [mul_pow,mul_pow,mul_pow]
    calc
      _ = ((X/(p:ℝ)*regulator p e)^p*(Y/(q:ℝ)*regulator q e)^q) * (R^p*R^q) := by ring
      _ ≤ (‖S/(k:ℂ)‖*regulator k e)^(2*k) * (R^p*R^q) :=
        mul_le_mul_of_nonneg_right (packet_normalization hp hq hk hX hY he S hS) (by positivity)
      _ = _ := by rw [← pow_add,hk]; simp only [mul_pow]
  have h₂ : d₁^(p*t)*d₂^(q*t) ≤ (D^(k*t))^2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ d₁^p*d₂^q by positivity) h₁ t
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at h
    rw [show 2*k*t=k*t*2 by ring] at h
    exact h.trans_eq (pow_mul D (k*t) 2)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [mul_pow] at hsq
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by unfold stageEnvelope; positivity) (pow_nonneg hD _))).mp
  calc
    _ ≤ ‖u‖^2 * ‖v‖^2 := hsq
    _ ≤ (stageEnvelope A B p N * d₁^(p*t)) * (stageEnvelope A B q N * d₂^(q*t)) :=
      mul_le_mul hu hv (by positivity) (by unfold stageEnvelope; positivity)
    _ = (stageEnvelope A B p N * stageEnvelope A B q N) * (d₁^(p*t)*d₂^(q*t)) := by ring
    _ ≤ (stageEnvelope A B k (N+1))^2 * (D^(k*t))^2 := by
      apply mul_le_mul (stage_geometric_mean hA B N hk) h₂ (by positivity) (by positivity)
    _ = _ := (mul_pow (stageEnvelope A B k (N+1)) (D^(k*t)) 2).symm
def realStageNormalizer {k : ℕ} (a : Fin k→ℝ) (x : Fin k→SpatialGap) (ε : ℝ) : ℝ :=
  ((1+∑ i,a i)/(k:ℝ))*((k:ℝ)⁻¹+ε⁻¹)*(1+‖x‖)

/-- The original corrected OS real slice starts the stage estimate
after the physical common cutoff, using exactly the denominators of
OS II (6.21). No extra polynomial in the cutoff or arity is hidden. -/
theorem corrected_OS_real_stage_zero {F : ScalarFamily} (h : ScalarOSAnalyticInput F) :
    ∃ (M B : ℕ) (C : ℝ), 0<M ∧ 0<C ∧
      ∀ (k : ℕ), 0<k → ∀ (t : Fin k→ℝ) (x : Fin k→SpatialGap), (∀ i,0<t i) →
        ∀ ε : ℝ, 0<ε →
        ‖actualRealSchwinger h (fun i => t i+ε) x‖ ≤
          C^k*(k:ℝ)^(B*k)*(realStageNormalizer (fun i => t i+ε) x ε)^(M*k) := by
  obtain ⟨M,B,A,C,hM,hA,hC,hG⟩ := actualRealSchwinger_growth h
  refine ⟨M,B+2*M,max 1 A*C,hM,by positivity,?_⟩
  intro k hk t x ht ε hε
  let a (i : Fin k) := t i+ε
  have ha (i : Fin k) : 0<a i := add_pos (ht i) hε
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hD : ∑ i,(a i)⁻¹ ≤ (k:ℝ)*ε⁻¹ := by
    calc
      _ ≤ ∑ _i : Fin k, ε⁻¹ := by
        apply Finset.sum_le_sum
        intro i _
        apply inv_anti₀ hε
        dsimp [a]
        linarith [ht i]
      _ = _ := by simp [nsmul_eq_mul]
  have hI : 1+∑ i,(a i)⁻¹ ≤ (k:ℝ)*((k:ℝ)⁻¹+ε⁻¹) := by
    rw [mul_add,mul_inv_cancel₀ hkR.ne']
    linarith
  have hSumA : 0≤∑ i,a i := Finset.sum_nonneg (fun i _ => (ha i).le)
  have hSumAInv : 0≤∑ i,(a i)⁻¹ := Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (ha i).le)
  have hT : 0≤1+∑ i,a i := add_nonneg zero_le_one hSumA
  have hX : 0≤1+‖x‖ := by positivity
  let D := realStageNormalizer a x ε
  have hD0 : 0≤D := by unfold D realStageNormalizer; positivity
  have hGeom : relativeActualGrowthFactor a x ≤ (k:ℝ)^2*D := by
    unfold relativeActualGrowthFactor
    calc
      _ ≤ (1+‖x‖)*(1+∑ i,a i)*((k:ℝ)*((k:ℝ)⁻¹+ε⁻¹)) :=
        mul_le_mul_of_nonneg_left hI (mul_nonneg hX hT)
      _ = _ := by
        dsimp only [D,realStageNormalizer]
        field_simp [hkR.ne']
        <;> ring
  have hF : ((k.factorial:ℕ):ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  have hm : 1≤max 1 A := le_max_left 1 A
  have hAk : A≤(max 1 A)^k := (le_max_right 1 A).trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ hm hk : (max 1 A)^1≤(max 1 A)^k))
  have hGeom0 : 0≤relativeActualGrowthFactor a x := by
    unfold relativeActualGrowthFactor
    positivity
  calc
    _ ≤ A*C^k*(k.factorial:ℝ)^B*(relativeActualGrowthFactor a x)^(M*k) := hG k a x ha
    _ ≤ ((max 1 A)^k)*C^k*((k:ℝ)^k)^B*((k:ℝ)^2*D)^(M*k) := by
      gcongr
    _ = _ := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_pow]
      have he : k*B+2*(M*k)=(B+2*M)*k := by ring
      rw [←he,pow_add]
      ring


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
