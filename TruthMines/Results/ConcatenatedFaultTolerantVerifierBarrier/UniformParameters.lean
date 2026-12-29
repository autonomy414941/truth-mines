module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.UniformCutEnergy

/-! Uniform quantitative parameters for every admissible depth and
concatenation level, including the selected-data-wire prefactor.
No lower bound on the given positive deformation parameter is used. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

theorem eventually_nat_rpow_small (A ε β : ℝ) (hA : 0<A) (hε : 0<ε) (hβ : 0<β) :
    ∃ N : ℕ,2≤N ∧ ∀ D≥N,A*(D:ℝ)^(-β)≤ε := by
  let T : ℝ := (A/ε)^(1/β)
  have hT : 0<T := Real.rpow_pos_of_pos (div_pos hA hε) _
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 T)
  have hN2 : 2≤N := by
    have hh : (2:ℝ)<N := (le_max_left _ _).trans_lt hN
    exact_mod_cast hh.le
  refine ⟨N,hN2,fun D hD => ?_⟩
  have hd : 0<(D:ℝ) := by have : 2≤D := hN2.trans hD; positivity
  have hTd : T≤(D:ℝ) := (le_max_right _ _).trans (hN.le.trans (by exact_mod_cast hD))
  have hpow : T^β=A/ε := by
    unfold T
    rw [←Real.rpow_mul (div_pos hA hε).le,one_div_mul_cancel hβ.ne',Real.rpow_one]
  have hle : A/ε≤(D:ℝ)^β := hpow ▸ Real.rpow_le_rpow hT.le hTd hβ.le
  have hp : 0<(D:ℝ)^β := Real.rpow_pos_of_pos hd _
  rw [Real.rpow_neg hd.le,←div_eq_mul_inv]
  exact (div_le_iff₀ hp).2 (by
    have hh := (div_le_iff₀ hε).1 hle
    linarith [mul_comm ((D:ℝ)^β) ε])

theorem deformation_noise_sq_bound (C κ d δ : ℝ) (_hC : 0<C) (hd : 0<d)
    (hδ : 0<δ) (hb : δ≤C*d^(-κ)) :
    d*δ^2≤C^2*d^(-(2*κ-1)) := by
  calc
    _ ≤ d*(C*d^(-κ))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hδ.le hb _) hd.le
    _ = C^2*d^(-(2*κ-1)) := by
      rw [mul_pow,←Real.rpow_natCast (d^(-κ)) 2,←Real.rpow_mul hd.le]
      push_cast
      calc
        _ = C^2*(d^(-κ*2)*d) := by ring
        _ = _ := by rw [←Real.rpow_add_one hd.ne', show -κ*2+1 = -(2*κ-1) by ring]

structure UniformDepthBounds (D L : ℕ) (δ c : ℝ) : Prop where
  delta_one : δ≤1
  rectangle_small : 27*(D:ℝ)*δ^2≤1/144
  energy_bound : 4*(3645*(D:ℝ)*δ^2)^L≤Real.exp (-c*(L:ℝ)*Real.log (D:ℝ))

theorem uniformDepthBounds (C κ : ℝ) (hC : 0<C) (hκ : 1/2<κ)
    (δ : ℕ→ℝ) (hδ : ∀ D : ℕ,1≤D → 0<δ D ∧ δ D≤C*(D:ℝ)^(-κ)) :
    ∃ D₁ : ℕ,2≤D₁ ∧ ∀ D≥D₁,∀ L≥1,UniformDepthBounds D L (δ D) ((2*κ-1)/8) := by
  let γ : ℝ := 2*κ-1
  let c : ℝ := γ/8
  have hγ : 0<γ := by dsimp [γ]; linarith
  have hc : 0<c := by dsimp [c]; positivity
  let A : ℝ := 100000*(1+C^2)
  have hA : 0<A := by dsimp [A]; positivity
  obtain ⟨D₁,hD₁,hlarge⟩ := eventually_nat_rpow_small A 1 c hA (by norm_num) hc
  refine ⟨D₁,hD₁,?_⟩
  intro D hD L hL
  let d : ℝ := D
  let q : ℝ := d*(δ D)^2
  have hD2 : 2≤D := hD₁.trans hD
  have hd1 : 1≤d := by change 1≤(D:ℝ); exact_mod_cast (show 1≤D by omega)
  have hd : 0<d := by linarith
  have hlog : 0≤Real.log d := Real.log_nonneg hd1
  obtain ⟨hδ0,hδb⟩ := hδ D (by omega)
  have hq0 : 0≤q := by dsimp [q]; positivity
  have hnoise : q≤C^2*d^(-γ) := deformation_noise_sq_bound C κ d (δ D) hC hd hδ0 hδb
  have hlargeD : A*d^(-c)≤1 := hlarge D hD
  have hsmallc : d^(-c)≤1/100000 := by
    have hp := Real.rpow_nonneg hd.le (-c)
    dsimp [A] at hlargeD
    nlinarith [mul_nonneg (sq_nonneg C) hp]
  have hsmallq : q≤1/100000 := by
    have hm := Real.rpow_le_rpow_of_exponent_le hd1 (show -γ≤ -c by dsimp [c]; linarith)
    exact hnoise.trans (by
      have hw := mul_le_mul_of_nonneg_left hm (sq_nonneg C)
      dsimp [A] at hlargeD
      nlinarith [Real.rpow_nonneg hd.le (-c)])
  have hbase : 14580*q≤d^(-2*c) := by
    have hcomp : d^(-γ+2*c)≤d^(-c) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by dsimp [c]; linarith)
    have hA' : 14580*C^2≤A := by dsimp [A]; nlinarith
    have he : (14580*C^2)*d^(-γ+2*c)≤1 :=
      ((mul_le_mul_of_nonneg_right hA' (Real.rpow_nonneg hd.le _)).trans
        (mul_le_mul_of_nonneg_left hcomp hA.le)).trans hlargeD
    have hp := Real.rpow_pos_of_pos hd (2*c)
    have hmul : 14580*q*d^(2*c)≤1 := by
      calc
        _ ≤ 14580*(C^2*d^(-γ))*d^(2*c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnoise (by norm_num)) hp.le
        _ = (14580*C^2)*d^(-γ+2*c) := by
          rw [Real.rpow_add hd]; ring
        _ ≤ _ := he
    rw [show -2*c=-(2*c) by ring,Real.rpow_neg hd.le]
    rw [←one_div]
    exact (le_div_iff₀ hp).2 hmul
  have hpowBound (m : ℕ) :
      (d^(-2*c))^m=Real.exp (-2*c*(m:ℝ)*Real.log d) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hd.le,Real.rpow_def_of_pos hd]
    congr 1
    ring
  have hEnergy : 4*(3645*q)^L≤Real.exp (-c*(L:ℝ)*Real.log d) := by
    have h4 : (4:ℝ)≤4^L := by
      calc (4:ℝ)=4^1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hL
    calc
      _ ≤ 4^L*(3645*q)^L := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (14580*q)^L := by rw [←mul_pow]; congr 1; ring
      _ ≤ (d^(-2*c))^L := pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp (-2*c*(L:ℝ)*Real.log d) := hpowBound L
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg ((by positivity : 0≤(L:ℝ))) (mul_nonneg hc.le hlog)]
  refine ⟨?_,?_,?_⟩
  · have hδsq : (δ D)^2≤q := by
      dsimp [q]
      nlinarith [mul_le_mul_of_nonneg_right hd1 (sq_nonneg (δ D))]
    nlinarith
  · change 27*d*(δ D)^2≤1/144
    dsimp [q] at hsmallq
    nlinarith
  · have he : 3645*(D:ℝ)*(δ D)^2=3645*q := by dsimp [q,d]; ring
    rw [he]
    exact hEnergy


end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
