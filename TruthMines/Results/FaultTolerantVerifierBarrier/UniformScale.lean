module

public import TruthMines.Results.FaultTolerantVerifierBarrier.TraceSeparation

/-! # Uniform logarithmic code scaling and superpolynomial tail estimates -/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder
namespace TruthMines.Results.FaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

theorem ft_exists_nat_rpow_neg_le {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ D : ℕ, N ≤ D → (D : ℝ) ^ (-β) ≤ η := by
  refine ⟨max 1 (Nat.ceil ((η⁻¹) ^ (1 / β))), le_max_left _ _, ?_⟩
  intro D hD
  have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hceil : (η⁻¹) ^ (1 / β) ≤ (D : ℝ) := by
    have hN : Nat.ceil ((η⁻¹) ^ (1 / β)) ≤ D := le_trans (le_max_right _ _) hD
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hpow : η⁻¹ ≤ (D : ℝ) ^ β := by
    have hnn : 0 ≤ (η⁻¹) ^ (1 / β) := Real.rpow_nonneg (inv_nonneg.mpr hη.le) _
    have hp := Real.rpow_le_rpow hnn hceil hβ.le
    have hmul : (1 / β) * β = 1 := one_div_mul_cancel hβ.ne'
    rwa [← Real.rpow_mul (inv_nonneg.mpr hη.le), hmul, Real.rpow_one] at hp
  have hprod : (D : ℝ) ^ β * (D : ℝ) ^ (-β) = 1 := by
    rw [← Real.rpow_add hD_pos, add_neg_cancel, Real.rpow_zero]
  have hneg_pos : 0 < (D : ℝ) ^ (-β) := Real.rpow_pos_of_pos hD_pos _
  calc (D : ℝ) ^ (-β)
      = η * (η⁻¹ * (D : ℝ) ^ (-β)) := by field_simp [hη.ne']
    _ ≤ η * ((D : ℝ) ^ β * (D : ℝ) ^ (-β)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow hneg_pos.le) hη.le
    _ = η := by rw [hprod, mul_one]

theorem ft_exists_nat_eight_ninths_pow_lt {c₁ c : ℝ} (hc₁ : 0 < c₁) (hc : 0 < c) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ D : ℕ, N ≤ D → (8 / 9 : ℝ) ^ D < c₁ * (D : ℝ) ^ (-c) := by
  set γ : ℝ := Real.log (9 / 8)
  have hγ : 0 < γ := Real.log_pos (by norm_num)
  set m : ℕ := Nat.ceil c + 2
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hcm : c + 1 ≤ (m : ℝ) := by
    have h1 : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
    have h2 : (m : ℝ) = (Nat.ceil c : ℝ) + 2 := by dsimp [m]; push_cast; ring
    linarith
  set K : ℝ := ((m : ℝ) / γ) ^ m
  have hK_pos : 0 < K := pow_pos (div_pos hm_real hγ) m
  obtain ⟨N, hN1, hN⟩ := ft_exists_nat_rpow_neg_le zero_lt_one (by positivity : 0 < c₁ / (2 * K))
  refine ⟨N, hN1, ?_⟩
  intro D hD
  have hD1 : 1 ≤ D := le_trans hN1 hD
  have hD_ge_one : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le zero_lt_one hD_ge_one
  have hexp_bound : ((γ * (D : ℝ)) / (m : ℝ)) ^ m ≤ (9 / 8 : ℝ) ^ D := by
    set x : ℝ := (γ * (D : ℝ)) / (m : ℝ)
    have hx_nn : 0 ≤ x := by positivity
    have hx_exp : x ≤ Real.exp x := by
      have := Real.add_one_le_exp x
      linarith
    calc x ^ m
        ≤ (Real.exp x) ^ m := pow_le_pow_left₀ hx_nn hx_exp m
      _ = Real.exp ((m : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((D : ℝ) * γ) := by
          congr 1
          dsimp [x]
          field_simp [hm_real.ne']
      _ = (Real.exp γ) ^ D := by rw [Real.exp_nat_mul]
      _ = (9 / 8 : ℝ) ^ D := by
          dsimp [γ]
          rw [Real.exp_log (by norm_num)]
  have hpow_le : (8 / 9 : ℝ) ^ D ≤ K * (D : ℝ) ^ (-(m : ℝ)) := by
    have h98_pos : (0 : ℝ) < (9 / 8 : ℝ) ^ D := by positivity
    have hDm_pos : (0 : ℝ) < (D : ℝ) ^ m := pow_pos hD_pos m
    have hinv_eq : (8 / 9 : ℝ) ^ D = ((9 / 8 : ℝ) ^ D)⁻¹ := by
      rw [← inv_pow]
      norm_num
    have hK_inv : ((γ * (D : ℝ)) / (m : ℝ)) ^ m = K⁻¹ * (D : ℝ) ^ m := by
      dsimp [K]
      rw [← inv_pow, inv_div]
      have hsplit : (γ * (D : ℝ)) / (m : ℝ) = (γ / (m : ℝ)) * (D : ℝ) := by ring
      rw [hsplit, mul_pow]
    have hpos_lhs : 0 < K⁻¹ * (D : ℝ) ^ m := by positivity
    rw [hK_inv] at hexp_bound
    have hinv_le : ((9 / 8 : ℝ) ^ D)⁻¹ ≤ (K⁻¹ * (D : ℝ) ^ m)⁻¹ :=
      (inv_le_inv₀ h98_pos hpos_lhs).mpr hexp_bound
    rw [hinv_eq]
    refine hinv_le.trans ?_
    rw [mul_inv, inv_inv, Real.rpow_neg hD_pos.le, Real.rpow_natCast]
  have hrpow_le : (D : ℝ) ^ (-(m : ℝ)) ≤ (D : ℝ) ^ (-1 : ℝ) * (D : ℝ) ^ (-c) := by
    rw [← Real.rpow_add hD_pos]
    refine Real.rpow_le_rpow_of_exponent_le hD_ge_one ?_
    linarith
  have hD_inv_le : K * (D : ℝ) ^ (-1 : ℝ) ≤ c₁ / 2 := by
    have h1 := hN D hD
    calc K * (D : ℝ) ^ (-1 : ℝ)
        ≤ K * (c₁ / (2 * K)) := mul_le_mul_of_nonneg_left h1 hK_pos.le
      _ = c₁ / 2 := by field_simp [hK_pos.ne']
  have hDc_pos : 0 < (D : ℝ) ^ (-c) := Real.rpow_pos_of_pos hD_pos _
  calc (8 / 9 : ℝ) ^ D
      ≤ K * (D : ℝ) ^ (-(m : ℝ)) := hpow_le
    _ ≤ K * ((D : ℝ) ^ (-1 : ℝ) * (D : ℝ) ^ (-c)) :=
        mul_le_mul_of_nonneg_left hrpow_le hK_pos.le
    _ = (K * (D : ℝ) ^ (-1 : ℝ)) * (D : ℝ) ^ (-c) := by ring
    _ ≤ (c₁ / 2) * (D : ℝ) ^ (-c) := mul_le_mul_of_nonneg_right hD_inv_le hDc_pos.le
    _ < c₁ * (D : ℝ) ^ (-c) :=
        mul_lt_mul_of_pos_right (by linarith) hDc_pos

/-- Largest row-count exponent with 2^s ≤ D^β (fallback zero for small inputs). -/
def ftChooseS (β : ℝ) (D : ℕ) : ℕ :=
  let S := (Finset.range D).filter fun s => ((2^s:ℕ):ℝ) ≤ (D:ℝ)^β
  if h : S.Nonempty then S.max' h else 0

theorem ftChooseS_max {β : ℝ} {D j : ℕ}
    (hj : j<D) (hpow : ((2^j:ℕ):ℝ)≤(D:ℝ)^β) :
    ftChooseS β D<D ∧ ((2^ftChooseS β D:ℕ):ℝ)≤(D:ℝ)^β ∧ j≤ftChooseS β D := by
  unfold ftChooseS
  let S := (Finset.range D).filter fun s => ((2^s:ℕ):ℝ) ≤ (D:ℝ)^β
  have hjS : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hpow⟩
  have hS : S.Nonempty := ⟨j,hjS⟩
  change (if h:S.Nonempty then S.max' h else 0)<D ∧
    ((2^(if h:S.Nonempty then S.max' h else 0):ℕ):ℝ)≤(D:ℝ)^β ∧
    j≤(if h:S.Nonempty then S.max' h else 0)
  simp only [hS,dif_pos]
  have hm := Finset.mem_filter.mp (S.max'_mem hS)
  exact ⟨Finset.mem_range.mp hm.1,hm.2,Finset.le_max' S j hjS⟩

theorem succ_le_two_pow (s : ℕ) : s+1≤2^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ]
    omega

/-- Uniform two-sided scale and enough depth for every layer, including padding. -/
theorem ftChooseS_eventually {β : ℝ} (hβ : 0<β) (hβ1 : β<1) :
    ∃ N : ℕ, 1≤N ∧ ∀ D : ℕ, N≤D →
      let s := ftChooseS β D
      8≤s ∧ ((2^s:ℕ):ℝ)≤(D:ℝ)^β ∧ (D:ℝ)^β<2*((2^s:ℕ):ℝ) ∧
      2*(2*s)+5+7*s≤D ∧ ftBlockExp s (2*s)≤D := by
  obtain ⟨N₁,hN₁,hone⟩ := ft_exists_nat_rpow_neg_le hβ
    (show 0<(1/256:ℝ) by norm_num)
  obtain ⟨N₂,hN₂,htwo⟩ := ft_exists_nat_rpow_neg_le (show 0<1-β by linarith)
    (show 0<(1/32:ℝ) by norm_num)
  refine ⟨max 32 (max N₁ N₂),by omega,?_⟩
  intro D hD
  dsimp only
  have hD32 : 32≤D := by omega
  have hDpos : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hD1 : 1≤(D:ℝ) := by exact_mod_cast (show 1≤D by omega)
  have hpos := Real.rpow_pos_of_pos hDpos β
  have hmul : (D:ℝ)^(-β)*(D:ℝ)^β=1 := by
    rw [← Real.rpow_add hDpos,neg_add_cancel,Real.rpow_zero]
  have hbig : (256:ℝ)≤(D:ℝ)^β := by
    have h := mul_le_mul_of_nonneg_right (hone D (by omega)) hpos.le
    rw [hmul] at h
    linarith
  have hsmall : (D:ℝ)^β≤D/32 := by
    have h := mul_le_mul_of_nonneg_right (htwo D (by omega)) hDpos.le
    have heq : (D:ℝ)^(-(1-β)) * D = (D:ℝ)^β := by
      calc
        _ = (D:ℝ)^(-(1-β))*(D:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hDpos,show -(1-β)+1=β by ring]
    rw [heq] at h
    linarith
  let s := ftChooseS β D
  obtain ⟨hlt,hupper,hs8⟩ := ftChooseS_max (β:=β) (D:=D) (j:=8)
    (by omega) (by norm_num; exact hbig)
  have hs_le : (s:ℝ)+1≤(D:ℝ)/32 := by
    have h := succ_le_two_pow s
    have hc : ((s+1:ℕ):ℝ)≤((2^s:ℕ):ℝ) := by exact_mod_cast h
    change ((s+1:ℕ):ℝ)≤((2^s:ℕ):ℝ) at hc
    rw [Nat.cast_add,Nat.cast_one] at hc
    exact hc.trans ((show ((2^s:ℕ):ℝ)≤(D:ℝ)^β from hupper).trans hsmall)
  have hnext : s+1<D := by
    have hs' : (s:ℝ)+1<(D:ℝ) := by linarith
    exact_mod_cast hs'
  have hlower : (D:ℝ)^β<2*((2^s:ℕ):ℝ) := by
    by_contra! h
    have hp : ((2^(s+1):ℕ):ℝ)≤(D:ℝ)^β := by
      rw [pow_succ,Nat.cast_mul]
      norm_num only [Nat.cast_ofNat]
      simpa [mul_comm] using h
    have hmax := (ftChooseS_max hnext hp).2.2
    change s+1≤s at hmax
    omega
  have hdepth : 2*(2*s)+5+7*s≤D := by
    have h : (2*(2*(s:ℝ))+5+7*(s:ℝ))≤(D:ℝ) := by linarith
    exact_mod_cast h
  exact ⟨hs8,hupper,hlower,hdepth,by unfold ftBlockExp; omega⟩

theorem ftScale_distance {β : ℝ} {D s : ℕ} (hs : 1≤s)
    (hlower : (D:ℝ)^β<2*((2^s:ℕ):ℝ)) :
    (1/4:ℝ)*(D:ℝ)^β≤((2^s-1:ℕ):ℝ) ∧
      (1/4:ℝ)*(D:ℝ)^β≤((3^s:ℕ):ℝ) := by
  have h2s : 2≤2^s := by
    simpa using Nat.pow_le_pow_right (by omega : 0<2) hs
  have hc : (2:ℝ)≤((2^s:ℕ):ℝ) := by exact_mod_cast h2s
  have hcast : ((2^s-1:ℕ):ℝ)=((2^s:ℕ):ℝ)-1 := by rw [Nat.cast_sub (show 1≤2^s by omega),Nat.cast_one]
  have h3 : ((2^s:ℕ):ℝ)≤((3^s:ℕ):ℝ) := by exact_mod_cast Nat.pow_le_pow_left (by omega : 2≤3) s
  rw [hcast]
  constructor <;> linarith

/-- Actual block width grows no faster than 2 D^(4β). -/
theorem ftScale_width {β : ℝ} {D s : ℕ} (hD : 0<D)
    (hupper : ((2^s:ℕ):ℝ)≤(D:ℝ)^β) :
    ((2^ftBlockExp s (2*s):ℕ):ℝ)≤2*(D:ℝ)^(4*β) := by
  have hq : ftBlockExp s (2*s)=4*s+1 := by unfold ftBlockExp; omega
  have hpow : ((2^s:ℕ):ℝ)^4≤((D:ℝ)^β)^4 :=
    pow_le_pow_left₀ (by positivity) hupper _
  have hDpos : 0≤(D:ℝ) := by positivity
  rw [← Real.rpow_natCast ((D:ℝ)^β) 4,← Real.rpow_mul hDpos] at hpow
  rw [hq, pow_succ,show 4*s=s*4 by omega,pow_mul]
  push_cast
  rw [mul_comm (4:ℝ) β]
  push_cast at hpow
  linarith

/-- For all sufficiently large D, the actual single-block rare-event bound
6 D M δ² is at most D^(-β), and is below the numerical rejection threshold. -/
theorem ftScale_faultBounds {C κ β : ℝ} (hC : 0<C) (hκ : (1/2:ℝ)<κ)
    (hβ : 0<β) (hβκ : 5*β<2*κ-1)
    (δ : ℕ→ℝ) (hδ : ∀ D : ℕ, 1≤D→0<δ D∧δ D≤C*(D:ℝ)^(-κ)) :
    ∃ N : ℕ, 1≤N ∧ ∀ D s : ℕ, N≤D →
      ((2^s:ℕ):ℝ)≤(D:ℝ)^β →
      0<δ D ∧ δ D≤1 ∧
      6*(D:ℝ)*((2^ftBlockExp s (2*s):ℕ):ℝ)*(δ D)^2≤(D:ℝ)^(-β) ∧
      (D:ℝ)^(-β)≤1/40 ∧ 4*(D:ℝ)^(-β)≤(D:ℝ)^(-(β/2)) := by
  have hγ : 0<2*κ-1-5*β := by linarith
  obtain ⟨N₁,hN₁,h1⟩ := ft_exists_nat_rpow_neg_le hγ (show 0<(12*C^2)⁻¹ by positivity)
  obtain ⟨N₂,hN₂,h2⟩ := ft_exists_nat_rpow_neg_le hβ (show 0<(1/40:ℝ) by norm_num)
  obtain ⟨N₃,hN₃,h3⟩ := ft_exists_nat_rpow_neg_le (show 0<β/2 by positivity)
    (show 0<(1/4:ℝ) by norm_num)
  obtain ⟨N₄,hN₄,h4⟩ := ft_exists_nat_rpow_neg_le (show 0<κ by linarith) (inv_pos.mpr hC)
  refine ⟨max N₁ (max N₂ (max N₃ N₄)),by omega,?_⟩
  intro D s hD hupper
  have hD1 : 1≤D := by omega
  have hDpos : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  obtain ⟨hdpos,hdle⟩ := hδ D hD1
  have hd1 : δ D≤1 := hdle.trans (by
    have hh := mul_le_mul_of_nonneg_left (h4 D (by omega)) hC.le
    rwa [mul_inv_cancel₀ hC.ne'] at hh)
  have hd2 : (δ D)^2≤C^2*(D:ℝ)^(-2*κ) := by
    have hh := pow_le_pow_left₀ hdpos.le hdle 2
    rw [mul_pow,← Real.rpow_natCast ((D:ℝ)^(-κ)) 2,← Real.rpow_mul hDpos.le] at hh
    convert hh using 2 <;> ring
  have hwidth := ftScale_width (show 0<D by omega) hupper
  have hsmall : 6*(D:ℝ)*((2^ftBlockExp s (2*s):ℕ):ℝ)*(δ D)^2 ≤ (D:ℝ)^(-β) := by
    calc
      _ ≤ 6*(D:ℝ)*(2*(D:ℝ)^(4*β))*(C^2*(D:ℝ)^(-2*κ)) := by gcongr
      _ = (12*C^2)*(D:ℝ)^(-(2*κ-1-5*β))*(D:ℝ)^(-β) := by
        have he : 1+4*β+(-2*κ)=-(2*κ-1-5*β)+(-β) := by ring
        calc
          _ = (6:ℝ)*(D:ℝ)^(1:ℝ)*(2*(D:ℝ)^(4*β))*(C^2*(D:ℝ)^(-2*κ)) := by rw [Real.rpow_one]
          _ = _ := by
            rw [show (6:ℝ)*(D:ℝ)^(1:ℝ)*(2*(D:ℝ)^(4*β))*(C^2*(D:ℝ)^(-2*κ)) =
          12*C^2*((D:ℝ)^(1:ℝ)*(D:ℝ)^(4*β)*(D:ℝ)^(-2*κ)) by ring]
            rw [← Real.rpow_add hDpos,← Real.rpow_add hDpos,he,Real.rpow_add hDpos]
            ring
      _ ≤ (1:ℝ)*(D:ℝ)^(-β) := by
        gcongr
        have hh := mul_le_mul_of_nonneg_left (h1 D (by omega)) (show 0≤12*C^2 by positivity)
        rwa [mul_inv_cancel₀ (show 12*C^2≠0 by positivity)] at hh
      _ = _ := one_mul _
  refine ⟨hdpos,hd1,hsmall,h2 D (by omega),?_⟩
  have hh := mul_le_mul_of_nonneg_right (h3 D (by omega))
    (Real.rpow_nonneg hDpos.le (-(β/2)))
  rw [← Real.rpow_add hDpos] at hh
  have he : -(β/2)+(-(β/2)) = -β := by ring
  rw [he] at hh
  linarith

theorem ftScale_noisyDensity {β : ℝ} {D s : ℕ} (hD : 1≤D)
    (hupper : ((2^s:ℕ):ℝ)≤(D:ℝ)^β) :
    ((1/80:ℝ)*(D:ℝ)^(-(4*β)))*((2^ftBlockExp s (2*s):ℕ):ℝ)≤1/40 := by
  have hpos : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  calc
    _ ≤ ((1/80:ℝ)*(D:ℝ)^(-(4*β)))*(2*(D:ℝ)^(4*β)) := by
      gcongr
      exact ftScale_width (by omega) hupper
    _ = (1/40:ℝ)*((D:ℝ)^(-(4*β))*(D:ℝ)^(4*β)) := by ring
    _ = _ := by rw [← Real.rpow_add hpos,neg_add_cancel,Real.rpow_zero,mul_one]

/-- The selected inverse-polynomial noise allowance eventually dominates the explicit
400 δ² D comparison rate of ABN24, Theorem 4.3. -/
theorem ftScale_sourceNoise_eventually {C κ β : ℝ} (hC : 0<C) (hβκ : 4*β<2*κ-1)
    (δ : ℕ→ℝ) (hδ : ∀ D : ℕ, 1≤D→0<δ D∧δ D≤C*(D:ℝ)^(-κ)) :
    ∃ N : ℕ, 1≤N ∧ ∀ D : ℕ, N≤D →
      400*(δ D)^2*(D:ℝ)≤(1/80:ℝ)*(D:ℝ)^(-(4*β)) := by
  have hγ : 0<2*κ-1-4*β := by linarith
  obtain ⟨N,hN,hs⟩ := ft_exists_nat_rpow_neg_le hγ (show 0<(32000*C^2)⁻¹ by positivity)
  refine ⟨N,hN,?_⟩
  intro D hD
  have hDpos : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  obtain ⟨hdpos,hdle⟩ := hδ D (by omega)
  have hd2 : (δ D)^2≤C^2*(D:ℝ)^(-2*κ) := by
    have hh := pow_le_pow_left₀ hdpos.le hdle 2
    rw [mul_pow,← Real.rpow_natCast ((D:ℝ)^(-κ)) 2,← Real.rpow_mul hDpos.le] at hh
    convert hh using 2 <;> ring
  calc
    _ ≤ 400*(C^2*(D:ℝ)^(-2*κ))*(D:ℝ) := by gcongr
    _ = 400*C^2*((D:ℝ)^(-2*κ)*(D:ℝ)^(1:ℝ)) := by rw [Real.rpow_one]; ring
    _ = 400*C^2*((D:ℝ)^(-(2*κ-1-4*β))*(D:ℝ)^(-(4*β))) := by
      rw [← Real.rpow_add hDpos,← Real.rpow_add hDpos]
      congr 2
      ring
    _ = (400*C^2*(D:ℝ)^(-(2*κ-1-4*β)))*(D:ℝ)^(-(4*β)) := by ring
    _ ≤ _ := by
      gcongr
      have hh := mul_le_mul_of_nonneg_left (hs D hD) (show 0≤400*C^2 by positivity)
      refine hh.trans_eq ?_
      field_simp
      <;> ring

/-- A growing exponent of a polynomially small quantity gives a superpolynomial tail. -/
theorem ftTail_lt {β c₁ c : ℝ} (hβ : 0<β) (hc₁ : 0<c₁) (hc : 0<c)
    (A : ℝ) (hA : 0<A) :
    ∃ N K : ℕ, 1≤N ∧ ∀ D M : ℕ, N≤D→K≤M→
      A*((D:ℝ)^(-β))^M < c₁*(D:ℝ)^(-c) := by
  obtain ⟨N,hN,hsmall⟩ := ft_exists_nat_rpow_neg_le (show 0<(1:ℝ) by norm_num)
    (show 0<c₁/(2*A) by positivity)
  let K := Nat.ceil ((c+1)/β)
  refine ⟨N,K,hN,?_⟩
  intro D M hD hM
  have hD1 : 1≤(D:ℝ) := by exact_mod_cast (show 1≤D by omega)
  have hDpos := zero_lt_one.trans_le hD1
  have hKM : ((K:ℕ):ℝ)≤(M:ℝ) := by exact_mod_cast hM
  have hceil : (c+1)/β≤(K:ℝ) := Nat.le_ceil _
  have hexp : -β*(M:ℝ)≤-c-1 := by
    have h := (div_le_iff₀ hβ).mp (hceil.trans hKM)
    linarith
  have hr := Real.rpow_le_rpow_of_exponent_le hD1 hexp
  rw [Real.rpow_sub hDpos] at hr
  calc
    _ = A*(D:ℝ)^(-β*(M:ℝ)) := by rw [← Real.rpow_natCast,← Real.rpow_mul hDpos.le]
    _ ≤ A*((D:ℝ)^(-c)/(D:ℝ)^(1:ℝ)) := mul_le_mul_of_nonneg_left hr hA.le
    _ = A*(D:ℝ)^(-1:ℝ)*(D:ℝ)^(-c) := by rw [Real.rpow_one,Real.rpow_neg hDpos.le (1:ℝ),Real.rpow_one]; ring
    _ ≤ (c₁/2)*(D:ℝ)^(-c) := by
      gcongr
      have h := mul_le_mul_of_nonneg_left (hsmall D hD) hA.le
      refine h.trans_eq ?_
      field_simp
    _ < _ := mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hDpos _)

end

end TruthMines.Results.FaultTolerantVerifierBarrier
