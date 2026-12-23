import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeEuclideanDirectionsProbe
import Mathlib.Analysis.Calculus.TaylorIntegral

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology SchwartzMap ContDiff BigOperators Interval Nat
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace OSWForwardTubeCollisionTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Weighted, arbitrary-order Taylor vanishing about a locus where
all jets vanish. The constant is independent of the point on the
locus or the point tending to it. -/
theorem weighted_flat_Taylor (f : 𝓢(E,G)) (p r : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ X Y : E, ‖X-Y‖≤1 →
      (∀ j : ℕ,iteratedFDeriv ℝ j (f:E→G) Y=0) →
      (1+‖X‖)^p*‖f X‖≤C*‖X-Y‖^(r+1) := by
  let A₀ := SchwartzMap.seminorm ℝ 0 (r+1) f
  let A₁ := SchwartzMap.seminorm ℝ p (r+1) f
  let B := (2:ℝ)^(p-1)*(A₀+A₁)
  have hB : 0≤B := by
    have h₀ : 0≤A₀ := apply_nonneg _ _
    have h₁ : 0≤A₁ := apply_nonneg _ _
    dsimp [B]; positivity
  have hpoly (Z : E) :
      (1+‖Z‖)^p*‖iteratedFDeriv ℝ (r+1) (f:E→G) Z‖≤B := by
    have hA₀ : ‖iteratedFDeriv ℝ (r+1) (f:E→G) Z‖≤A₀ := by
      simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm ℝ 0 (r+1) f Z
    have hA₁ : ‖Z‖^p*‖iteratedFDeriv ℝ (r+1) (f:E→G) Z‖≤A₁ := SchwartzMap.le_seminorm ℝ p (r+1) f Z
    refine (mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg Z) p) (norm_nonneg _)).trans ?_
    rw [one_pow, mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hA₀ hA₁) (by positivity)
  let C := (r.factorial:ℝ)⁻¹ * ((2:ℝ)^p*B)
  refine ⟨C,by dsimp [C]; positivity,fun X Y hXY hY=>?_⟩
  let d := X-Y
  let U (s : ℝ) := Y+s • d
  let g (s : ℝ) := (1-s)^r • iteratedFDeriv ℝ (r+1) (f:E→G) (U s) (fun _=>d)
  let Q := ((2:ℝ)^p*B)*‖d‖^(r+1)/(1+‖X‖)^p
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have htime (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖g s‖≤Q := by
    have hd : 0≤1-s := sub_nonneg.mpr hs.2
    have h1 : (1-s)^r≤1 := pow_le_one₀ hd (by linarith [hs.1])
    have hD (s : ℝ) :
        ‖iteratedFDeriv ℝ (r+1) (f:E→G) (U s) (fun _=>d)‖ ≤
        ‖iteratedFDeriv ℝ (r+1) (f:E→G) (U s)‖ * ‖d‖^(r+1) := by
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (iteratedFDeriv ℝ (r+1) (f:E→G) (U s)).le_opNorm (fun _=>d)
    have hnear : ‖X-U s‖≤1 := by
      have e : X-U s=(1-s) • d := by
        dsimp [U,d]; module
      rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
      exact (mul_le_mul_of_nonneg_left hXY hd).trans (by linarith [hs.1])
    have hw : (1+‖X‖)^p ≤ (2:ℝ)^p*(1+‖U s‖)^p := by
      rw [←mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have e : (X-U s)+U s=X := by abel
      have h := norm_add_le (X-U s) (U s)
      rw [e] at h
      nlinarith [norm_nonneg (U s)]
    have hg : ‖g s‖ ≤ ‖iteratedFDeriv ℝ (r+1) (f:E→G) (U s)‖*‖d‖^(r+1) := by
      dsimp [g]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hd r)]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hD s)
    apply (le_div_iff₀ (show 0<(1+‖X‖)^p by positivity)).mpr
    calc
      _ ≤ (‖iteratedFDeriv ℝ (r+1) (f:E→G) (U s)‖*‖d‖^(r+1))*
          ((2:ℝ)^p*(1+‖U s‖)^p) :=
        mul_le_mul hg hw (by positivity) (by positivity)
      _ = (((2:ℝ)^p*‖d‖^(r+1))*((1+‖U s‖)^p*‖iteratedFDeriv ℝ (r+1) (f:E→G) (U s)‖)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hpoly (U s)) (by positivity)).trans_eq (by ring)
  have hint : ‖∫ s in 0..1,g s‖≤Q := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=1) (f:=g) (C:=Q) (fun s hs=>htime s (by simpa using (uIoc_subset_uIcc hs)))
    simpa using H
  have hTaylor : f X = (r.factorial:ℝ)⁻¹ • ∫ s in 0..1,g s := by
    have hf : ∀ s : ℝ, s∈Icc (0:ℝ) 1 → ContDiffAt ℝ (r+1) (f:E→G) (Y+s • d) :=
      fun _ _=>(f.smooth _).contDiffAt
    have h := map_add_eq_sum_add_integral_iteratedFDeriv hf
    have e : Y+d=X := by dsimp [d]; abel
    simpa only [e,hY,zero_apply,smul_zero,Finset.sum_const_zero,zero_add,g,U] using h
  rw [hTaylor,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hDen : (1+‖X‖)^p≠0 := by positivity
  calc
    _ ≤ (1+‖X‖)^p*((r.factorial:ℝ)⁻¹*Q) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint (by positivity)) (by positivity)
    _ = _ := by dsimp [Q,C,d]; field_simp [hDen]

#print axioms weighted_flat_Taylor
end OSWForwardTubeCollisionTaylor

namespace OSWForwardTubeCollisionTaylor

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform high-order vanishing of any prescribed Schwartz jet next
to a point of infinite-order vanishing. This includes the same weights
as the original Schwartz topology. -/
theorem weighted_flat_Taylor_jet (j : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (f : 𝓢(E,G)) (p r : ℕ),
    ∃ C : ℝ, 0≤C ∧ ∀ X Y : E, ‖X-Y‖≤1 →
      (∀ l : ℕ,iteratedFDeriv ℝ l (f:E→G) Y=0) →
      (1+‖X‖)^p*‖iteratedFDeriv ℝ j (f:E→G) X‖≤C*‖X-Y‖^(r+1) := by
  induction j with
  | zero =>
    intro G _ _ _ f p r
    simpa only [norm_iteratedFDeriv_zero] using weighted_flat_Taylor f p r
  | succ j ih =>
    intro G _ _ _ f p r
    let g := SchwartzMap.fderivCLM ℝ E G f
    obtain ⟨C,hC,H⟩ := ih g p r
    refine ⟨C,hC,fun X Y hXY hY=>?_⟩
    have hnorm (l : ℕ) (Z : E) :
      ‖iteratedFDeriv ℝ l (g:E→E→L[ℝ]G) Z‖=‖iteratedFDeriv ℝ (l+1) (f:E→G) Z‖ :=
      norm_iteratedFDeriv_fderiv
    have hnew (l : ℕ) : iteratedFDeriv ℝ l (g:E→E→L[ℝ]G) Y=0 := by
      rw [←norm_eq_zero,hnorm,hY,norm_zero]
    rw [←hnorm]
    exact H X Y hXY hnew

#print axioms weighted_flat_Taylor_jet
end OSWForwardTubeCollisionTaylor
