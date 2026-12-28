module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.GroundReadout

/-! Uniform quantitative parameters for every admissible depth and
concatenation level, and a logarithmic integer matching schedule.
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
  single_small : readoutErrorBound true D L δ<1/20
  archive_bound : readoutErrorBound false D L δ≤Real.exp (-c*(3^L:ℕ)*Real.log (D:ℝ))
  archive_small : readoutErrorBound false D L δ<1/20
  energy_bound : 4*(135*(D:ℝ)*δ^2)^L≤Real.exp (-c*(L:ℝ)*Real.log (D:ℝ))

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
  have hbase : 540*q≤d^(-2*c) := by
    have hcomp : d^(-γ+2*c)≤d^(-c) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by dsimp [c]; linarith)
    have hA' : 540*C^2≤A := by dsimp [A]; nlinarith
    have he : (540*C^2)*d^(-γ+2*c)≤1 :=
      ((mul_le_mul_of_nonneg_right hA' (Real.rpow_nonneg hd.le _)).trans
        (mul_le_mul_of_nonneg_left hcomp hA.le)).trans hlargeD
    have hp := Real.rpow_pos_of_pos hd (2*c)
    have hmul : 540*q*d^(2*c)≤1 := by
      calc
        _ ≤ 540*(C^2*d^(-γ))*d^(2*c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnoise (by norm_num)) hp.le
        _ = (540*C^2)*d^(-γ+2*c) := by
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
  have hEnergy : 4*(135*q)^L≤Real.exp (-c*(L:ℝ)*Real.log d) := by
    have h4 : (4:ℝ)≤4^L := by
      calc (4:ℝ)=4^1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hL
    calc
      _ ≤ 4^L*(135*q)^L := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (540*q)^L := by rw [←mul_pow]; congr 1; ring
      _ ≤ (d^(-2*c))^L := pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp (-2*c*(L:ℝ)*Real.log d) := hpowBound L
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg ((by positivity : 0≤(L:ℝ))) (mul_nonneg hc.le hlog)]
  let r := 3^L
  let m := (r+1)/2
  have hr : 1≤r := Nat.one_le_iff_ne_zero.2 (by dsimp [r]; positivity)
  have hm : r≤2*m := by dsimp [m]; omega
  have hmR : (r:ℝ)≤2*(m:ℝ) := by exact_mod_cast hm
  have hArchive : (2:ℝ)^r*(60*q)^m≤Real.exp (-c*(r:ℝ)*Real.log d) := by
    have h2 : (2:ℝ)^r≤4^m := by
      calc
        _ ≤ (2:ℝ)^(2*m) := pow_le_pow_right₀ (by norm_num) hm
        _ = _ := by rw [pow_mul]; norm_num
    have hb : 240*q≤d^(-2*c) := (by nlinarith : 240*q≤540*q).trans hbase
    calc
      _ ≤ 4^m*(60*q)^m := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (240*q)^m := by rw [←mul_pow]; congr 1; ring
      _ ≤ (d^(-2*c))^m := pow_le_pow_left₀ (by positivity) hb _
      _ = Real.exp (-2*c*(m:ℝ)*Real.log d) := hpowBound m
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hh := mul_le_mul_of_nonneg_right hmR (mul_nonneg hc.le hlog)
        linarith)
  have hArcSmall : Real.exp (-c*(r:ℝ)*Real.log d)≤d^(-c) := by
    rw [Real.rpow_def_of_pos hd]
    apply Real.exp_le_exp.mpr
    have hrR : (1:ℝ)≤r := by exact_mod_cast hr
    nlinarith [mul_le_mul_of_nonneg_right hrR (mul_nonneg hc.le hlog)]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hδsq : (δ D)^2≤q := by
      dsimp [q]
      nlinarith [mul_le_mul_of_nonneg_right hd1 (sq_nonneg (δ D))]
    nlinarith
  · change 27*d*(δ D)^2≤1/144
    dsimp [q] at hsmallq
    nlinarith
  · change 123*d*(δ D)^2<1/20
    dsimp [q] at hsmallq
    nlinarith
  · change (2:ℝ)^r*(60*d*(δ D)^2)^m≤_
    convert hArchive using 1
    ring
  · change (2:ℝ)^r*(60*d*(δ D)^2)^m<1/20
    have he : 60*d*(δ D)^2=60*q := by dsimp [q]; ring
    rw [he]
    exact hArchive.trans_lt (hArcSmall.trans_lt (hsmallc.trans_lt (by norm_num)))
  · have he : 135*(D:ℝ)*(δ D)^2=135*q := by dsimp [q,d]; ring
    rw [he]
    exact hEnergy

def matchingLevel (α : ℝ) (D : ℕ) : ℕ :=
  ⌈α*Real.log (D:ℝ)/(6*Real.log 2)⌉₊

theorem matchingLevel_bounds (α : ℝ) (hα : 0<α) {D : ℕ} (hD : 2≤D) :
    1≤matchingLevel α D ∧
    (D:ℝ)^α≤((2^(6*matchingLevel α D):ℕ):ℝ) ∧
    ((2^(6*matchingLevel α D+4):ℕ):ℝ)≤1024*(D:ℝ)^α := by
  let d : ℝ := D
  let x := α*Real.log d/(6*Real.log 2)
  have hd : 1<d := by change 1<(D:ℝ); exact_mod_cast (show 1<D by omega)
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlogd : 0<Real.log d := Real.log_pos hd
  have hx : 0<x := by dsimp [x]; positivity
  let l := matchingLevel α D
  have hl : x≤(l:ℝ) := Nat.le_ceil _
  have hl' : (l:ℝ)<x+1 := Nat.ceil_lt_add_one hx.le
  have hxl : α*Real.log d≤(6*Real.log 2)*(l:ℝ) := by
    dsimp [x] at hl
    have hh := (div_le_iff₀ (by positivity : 0<6*Real.log 2)).1 hl
    linarith [mul_comm (l:ℝ) (6*Real.log 2)]
  have hxu : (6*Real.log 2)*(l:ℝ)<α*Real.log d+6*Real.log 2 := by
    dsimp [x] at hl'
    have hh := mul_lt_mul_of_pos_left hl' (show 0<6*Real.log 2 by positivity)
    have he : (6*Real.log 2)*(α*Real.log d/(6*Real.log 2)+1)=α*Real.log d+6*Real.log 2 := by
      field_simp
    rwa [he] at hh
  refine ⟨by exact_mod_cast (show (0:ℝ)<l by linarith),?_,?_⟩
  · push_cast
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by linarith : 0<d),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  · have hexp : (1024:ℝ)=Real.exp (10*Real.log 2) := by
      rw [mul_comm (10:ℝ),←Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast]
      norm_num
    push_cast
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      Real.rpow_def_of_pos (by linarith : 0<d),hexp,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith

theorem matchingLevel_schedule (α : ℝ) (hα : 0<α) :
    ∃ N : ℕ,∀ D≥N,29*matchingLevel α D+6<D := by
  let A := 58*α/(6*Real.log 2)
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0<A := by dsimp [A]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 ((A+36)^2))
  refine ⟨N,fun D hD => ?_⟩
  let d : ℝ := D
  have hd : 0<d := by
    have h : (2:ℝ)<D := (le_max_left _ _).trans_lt (hN.trans_le (by change (N:ℝ)≤(D:ℝ); exact_mod_cast hD))
    linarith
  have hd1 : 1≤d := by
    have h : (2:ℝ)<D := (le_max_left _ _).trans_lt (hN.trans_le (by change (N:ℝ)≤(D:ℝ); exact_mod_cast hD))
    change 1≤(D:ℝ); linarith
  let s := Real.sqrt d
  have hspos : 0<s := Real.sqrt_pos.2 hd
  have hsSq : s^2=d := Real.sq_sqrt hd.le
  have hS : A+36≤s := by
    have hbig : (A+36)^2<d := (le_max_right _ _).trans_lt (hN.trans_le (by change (N:ℝ)≤(D:ℝ); exact_mod_cast hD))
    by_contra hn
    have hlt := lt_of_not_ge hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le) (show 0≤s+A+36 by linarith)]
  have hlog : Real.log d≤2*s := by
    have hl := Real.log_le_sub_one_of_pos hspos
    have hsq : Real.log d=2*Real.log s := by rw [←hsSq,Real.log_pow]; norm_num
    linarith
  let x := α*Real.log d/(6*Real.log 2)
  have hx : 0≤x := div_nonneg (mul_nonneg hα.le (Real.log_nonneg hd1)) (by positivity)
  have hceil : (matchingLevel α D:ℝ)<x+1 := Nat.ceil_lt_add_one hx
  have hxs : 29*x≤A*s := by
    dsimp [x,A]
    calc
      _ = (29*(α*Real.log d))/(6*Real.log 2) := by ring
      _ ≤ (58*α*s)/(6*Real.log 2) := by
        apply (div_le_div_iff_of_pos_right (show 0<6*Real.log 2 by positivity)).2
        nlinarith [mul_le_mul_of_nonneg_left hlog hα.le]
      _ = _ := by ring
  have hdS : A*s+36*s≤d := by
    rw [←hsSq]
    nlinarith [mul_le_mul_of_nonneg_right hS hspos.le]
  have hs1 : 1≤s := by linarith
  have hh : 29*(matchingLevel α D:ℝ)+6<(D:ℝ) := by change _<d; linarith
  exact_mod_cast hh

theorem matching_schedule (C κ : ℝ) (hC : 0<C) (_hκ : 1/2<κ)
    (δ : ℕ→ℝ) (hδ : ∀ D : ℕ,1≤D → 0<δ D ∧ δ D≤C*(D:ℝ)^(-κ))
    (D₁ : ℕ) (hD₁ : 2≤D₁) (α : ℝ) (hα : 0<α) (ha : α<2*κ-1) :
    ∃ (Lα : ℕ→ℕ) (Dα : ℕ),D₁≤Dα ∧ ∀ D≥Dα,
      1≤Lα D ∧ 29*Lα D+6<D ∧ (D:ℝ)^α≤((2^(6*Lα D):ℕ):ℝ) ∧
      400*(δ D)^2*(D:ℝ)≤(1/40:ℝ)/((2^(6*Lα D+4):ℕ):ℝ) := by
  let γ := 2*κ-1
  have hγ : 0<γ-α := by dsimp [γ]; linarith
  obtain ⟨N,_,hN⟩ := eventually_nat_rpow_small (409600*C^2) (1/40) (γ-α) (by positivity) (by norm_num) hγ
  obtain ⟨N',hN'⟩ := matchingLevel_schedule α hα
  let Dα := max D₁ (max N N')
  refine ⟨matchingLevel α,Dα,le_max_left _ _,?_⟩
  intro D hD
  have hD1 : D₁≤D := (le_max_left _ _).trans hD
  have hD2 := hD₁.trans hD1
  have hNle : N≤D := ((le_max_left _ _).trans (le_max_right _ _)).trans hD
  have hN'le : N'≤D := ((le_max_right _ _).trans (le_max_right _ _)).trans hD
  obtain ⟨hL,hpow,hM⟩ := matchingLevel_bounds α hα hD2
  let d : ℝ := D
  have hd : 0<d := by
    change 0<(D:ℝ)
    exact_mod_cast (show 0<D by omega)
  obtain ⟨hδ0,hδb⟩ := hδ D (by omega)
  have hn := deformation_noise_sq_bound C κ d (δ D) hC hd hδ0 hδb
  refine ⟨hL,hN' D hN'le,hpow,?_⟩
  apply (le_div_iff₀ (by positivity : 0<((2^(6*matchingLevel α D+4):ℕ):ℝ))).2
  calc
    _ = (400*(d*(δ D)^2))*((2^(6*matchingLevel α D+4):ℕ):ℝ) := by dsimp [d]; ring
    _ ≤ (400*(C^2*d^(-γ)))*(1024*d^α) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hn (by norm_num)
      · exact hM
      · positivity
      · positivity
    _ = 409600*C^2*d^(-(γ-α)) := by rw [show -(γ-α)= -γ+α by ring,Real.rpow_add hd]; ring
    _ ≤ _ := hN D hNle

theorem matching_schedule_global (C κ : ℝ) (hC : 0<C)
    (δ : ℕ→ℝ) (hδ : ∀ D : ℕ,1≤D → 0<δ D ∧ δ D≤C*(D:ℝ)^(-κ))
    (D₁ : ℕ) (hD₁ : 36≤D₁) (α : ℝ) (hα : 0<α) (ha : α<2*κ-1) :
    ∃ (Lα : ℕ→ℕ) (Dα : ℕ),D₁≤Dα ∧
      (∀ D≥D₁,1≤Lα D ∧ 29*Lα D+6<D) ∧
      ∀ D≥Dα,(D:ℝ)^α≤((2^(6*Lα D):ℕ):ℝ) ∧
      ((2^(6*Lα D+4):ℕ):ℝ)≤1024*(D:ℝ)^α ∧
      400*(δ D)^2*(D:ℝ)≤(1/40:ℝ)/((2^(6*Lα D+4):ℕ):ℝ) := by
  let γ := 2*κ-1
  have hγ : 0<γ-α := by dsimp [γ]; linarith
  obtain ⟨N,_,hN⟩ := eventually_nat_rpow_small (409600*C^2) (1/40) (γ-α) (by positivity) (by norm_num) hγ
  obtain ⟨N',hN'⟩ := matchingLevel_schedule α hα
  let Dα := max D₁ (max N N')
  let Lα : ℕ→ℕ := fun D => if Dα≤D then matchingLevel α D else 1
  have hN'α : N'≤Dα := (le_max_right N N').trans (le_max_right D₁ (max N N'))
  have hα1 : D₁≤Dα := le_max_left _ _
  refine ⟨Lα,Dα,hα1,?_,?_⟩
  · intro D hD
    by_cases h : Dα≤D
    · simp only [Lα, ite_eq_left h]
      exact ⟨(matchingLevel_bounds α hα (by omega)).1,hN' D (hN'α.trans h)⟩
    · simp only [Lα, ite_eq_right h]
      omega
  intro D hD
  simp only [Lα, ite_eq_left hD]
  have hD1 : D₁≤D := hα1.trans hD
  have hD2 : 2≤D := by omega
  have hNle : N≤D := ((le_max_left _ _).trans (le_max_right _ _)).trans hD
  obtain ⟨hL,hpow,hM⟩ := matchingLevel_bounds α hα hD2
  let d : ℝ := D
  have hd : 0<d := by
    change 0<(D:ℝ)
    exact_mod_cast (show 0<D by omega)
  obtain ⟨hδ0,hδb⟩ := hδ D (by omega)
  have hn := deformation_noise_sq_bound C κ d (δ D) hC hd hδ0 hδb
  refine ⟨hpow,hM,?_⟩
  apply (le_div_iff₀ (by positivity : 0<((2^(6*matchingLevel α D+4):ℕ):ℝ))).2
  calc
    _ = (400*(d*(δ D)^2))*((2^(6*matchingLevel α D+4):ℕ):ℝ) := by dsimp [d]; ring
    _ ≤ (400*(C^2*d^(-γ)))*(1024*d^α) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hn (by norm_num)
      · exact hM
      · positivity
      · positivity
    _ = 409600*C^2*d^(-(γ-α)) := by rw [show -(γ-α)= -γ+α by ring,Real.rpow_add hd]; ring
    _ ≤ _ := hN D hNle


end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
