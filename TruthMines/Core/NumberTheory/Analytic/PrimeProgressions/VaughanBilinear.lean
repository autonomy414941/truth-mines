module

public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.MaximalBilinear

/-!
# Dyadic convolution means in Vaughan's basic mean-value theorem

The maximal bilinear large sieve is applied to rectangles cut by an arbitrary product
threshold. Coefficient energies are kept as a product, so the type I and type II estimates
can use their different sharp logarithmic exponents.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Finset LargeSieve

private theorem sqrt_rectangle_le {X Q u M N : ℝ}
    (hQ : 0 ≤ Q) (hu : 0 < u)
    (hM : u ≤ M) (hN : u ≤ N) (hMN : M*N ≤ X) :
    Real.sqrt ((M+Q^2)*(N+Q^2)*M*N) ≤
      X+2*Q*X/Real.sqrt u+Q^2*Real.sqrt X := by
  have hM0 : 0 ≤ M := hu.le.trans hM
  have hN0 : 0 ≤ N := hu.le.trans hN
  have hM' : Real.sqrt (M*(M+Q^2)) ≤ M+Q*Real.sqrt M := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt hM0,mul_nonneg (mul_nonneg hM0 hQ) (Real.sqrt_nonneg M)]
  have hN' : Real.sqrt (N*(N+Q^2)) ≤ N+Q*Real.sqrt N := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt hN0,mul_nonneg (mul_nonneg hN0 hQ) (Real.sqrt_nonneg N)]
  have hMu : M*Real.sqrt N ≤ X/Real.sqrt u := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hu)]
    calc
      _ ≤ M*Real.sqrt N*Real.sqrt N := by gcongr
      _ = M*N := by rw [mul_assoc,Real.mul_self_sqrt hN0]
      _ ≤ X := hMN
  have hNu : N*Real.sqrt M ≤ X/Real.sqrt u := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hu)]
    calc
      _ ≤ N*Real.sqrt M*Real.sqrt M := by gcongr
      _ = M*N := by rw [mul_assoc,Real.mul_self_sqrt hM0,mul_comm]
      _ ≤ X := hMN
  have hS : Real.sqrt M * Real.sqrt N ≤ Real.sqrt X := by
    rw [← Real.sqrt_mul hM0]
    exact Real.sqrt_le_sqrt hMN
  calc
    _ = Real.sqrt (M*(M+Q^2))*Real.sqrt (N*(N+Q^2)) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    _ ≤ (M+Q*Real.sqrt M)*(N+Q*Real.sqrt N) := by gcongr
    _ = M*N+Q*(M*Real.sqrt N)+Q*(N*Real.sqrt M)+Q^2*(Real.sqrt M*Real.sqrt N) := by ring
    _ ≤ X+Q*(X/Real.sqrt u)+Q*(X/Real.sqrt u)+Q^2*Real.sqrt X := by gcongr
    _ = _ := by ring

private theorem convolution_block_eq {q M N Y : ℕ} (hM : 1 ≤ M) (hY : Y < M*(N+1))
    (χ : DirichletCharacter ℂ q) (a b : ℕ → ℂ) :
    (∑ m ∈ Ioc M (2*M), a m*χ (m : ZMod q) *
      ∑ n ∈ Ioc 0 (Y/m), b n*χ (n : ZMod q)) =
      ∑ m ∈ Ioc 0 M, ∑ n ∈ Ioc 0 N,
        if (M+m)*n ≤ Y then a (M+m)*b n*χ (((M+m)*n : ℕ) : ZMod q) else 0 := by
  classical
  symm
  refine sum_nbij (fun m => M+m) (fun m hm => ?_) (fun m _ m' _ he => ?_)
    (fun m hm => ?_) (fun m hm => ?_)
  · have h := mem_Ioc.mp hm
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · change M+m=M+m' at he
    omega
  · have h := mem_Ioc.mp hm
    refine ⟨m-M,mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
    change M+(m-M)=m
    omega
  · have hmp : 0 < M+m := by omega
    have hdiv : Y/(M+m) ≤ N := by
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul hmp).mpr
      rw [mul_comm]
      exact hY.trans_le (Nat.mul_le_mul_right _ (by omega))
    rw [← sum_filter,mul_sum]
    refine sum_congr ?_ fun n _ => ?_
    · ext n
      simp only [mem_filter,mem_Ioc]
      constructor
      · rintro ⟨⟨hn0,_⟩,hp⟩
        exact ⟨hn0,(Nat.le_div_iff_mul_le hmp).mpr (by rwa [mul_comm])⟩
      · rintro ⟨hn0,hn'⟩
        exact ⟨⟨hn0,hn'.trans hdiv⟩,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hmp).mp hn'⟩
    · rw [Nat.cast_mul,map_mul]
      ring

/-- One dyadic convolution block, uniformly over all character-dependent cutoffs. -/
theorem vaughan_convolution_block_le (Q X u M N : ℕ)
    (hu : 1 ≤ u) (hM : u ≤ M) (hN : u ≤ N)
    (hMX : M ≤ X) (hNX : N ≤ X) (hMN : M*N ≤ X)
    (a b : ℕ → ℂ) (Y : (q : ℕ) → DirichletCharacter ℂ q → ℕ)
    (hY : ∀ q χ, Y q χ < M*(N+1)) {C : ℝ} (hC : 0 ≤ C)
    (henergy : (∑ m ∈ Ioc 0 M, ‖a (M+m)‖^2)*(∑ n ∈ Ioc 0 N, ‖b n‖^2) ≤
      C^2*M*N*(1+Real.log X)^4) :
    primitiveWeightedSum Q (fun q χ =>
      ‖∑ m ∈ Ioc M (2*M), a m*χ (m : ZMod q) *
        ∑ n ∈ Ioc 0 (Y q χ/m), b n*χ (n : ZMod q)‖) ≤
      16*C*(1+Real.log X)^4*(X+2*Q*X/Real.sqrt u+Q^2*Real.sqrt X) := by
  have hm1 : 1 ≤ M := hu.trans hM
  have hn1 : 1 ≤ N := hu.trans hN
  have hu' : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  let L := 1+Real.log X
  have hL : 0 ≤ L := by dsimp [L]; have := Real.log_natCast_nonneg X; linarith
  have hlogM : Real.log M ≤ Real.log X := Real.log_le_log (by exact_mod_cast (show 0<M by omega)) (by exact_mod_cast hMX)
  have hlogN : Real.log N ≤ Real.log X := Real.log_le_log (by exact_mod_cast (show 0<N by omega)) (by exact_mod_cast hNX)
  have hclM : (Nat.clog 2 M:ℝ)+1 ≤ 2*L := (clog_levels_le_log hm1).trans (by dsimp [L]; linarith)
  have hclN : (Nat.clog 2 N:ℝ)+1 ≤ 2*L := (clog_levels_le_log hn1).trans (by dsimp [L]; linarith)
  let U := ∑ m ∈ Ioc 0 M, ‖a (M+m)‖^2
  let V := ∑ n ∈ Ioc 0 N, ‖b n‖^2
  let P : ℝ := (M+(Q:ℝ)^2)*(N+(Q:ℝ)^2)
  have hU : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hs : Real.sqrt (P*U*V) ≤ C*L^2*Real.sqrt (P*M*N) := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    calc
      _ = P*(U*V) := by ring
      _ ≤ P*(C^2*M*N*L^4) := mul_le_mul_of_nonneg_left henergy hP
      _ = _ := by ring
  have h := maximal_bilinear_large_sieve Q M 0 M N hm1 hn1 (fun n => a (M+n)) b Y
  simp only [zero_add] at h
  have h' := sqrt_rectangle_le (X := (X:ℝ)) (Q := (Q:ℝ)) (u := (u:ℝ))
    (M := (M:ℝ)) (N := (N:ℝ)) (by positivity) hu'
    (by exact_mod_cast hM) (by exact_mod_cast hN) (by exact_mod_cast hMN)
  simp_rw [convolution_block_eq hm1 (hY _ _)] 
  calc
    _ ≤ 4*((Nat.clog 2 M:ℝ)+1)*((Nat.clog 2 N:ℝ)+1)*Real.sqrt (P*U*V) := h
    _ ≤ 16*L^2*(C*L^2*Real.sqrt (P*M*N)) := by
      calc
        _ ≤ 4*(2*L)*(2*L)*(C*L^2*Real.sqrt (P*M*N)) := by gcongr
        _ = _ := by ring
    _ ≤ _ := by
      dsimp [L,P] at *
      calc
        _ ≤ 16*(1+Real.log X)^2*(C*(1+Real.log X)^2*
          (X+2*Q*X/Real.sqrt u+Q^2*Real.sqrt X)) := by gcongr
        _ = _ := by ring


private theorem sum_Ioc_scaled_pow (u D : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ Ioc u (u*2^D), f m =
      ∑ j ∈ range D, ∑ m ∈ Ioc (u*2^j) (2*(u*2^j)), f m := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ,← ih]
    have h1 : u ≤ u*2^D := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : u*2^D ≤ 2*(u*2^D) := by omega
    rw [sum_Ioc_consecutive f h1 h2]
    simp [pow_succ,mul_comm,mul_left_comm]

/-- Dyadic convolution mean for coefficients supported below `X/u`. The product-energy
condition is only needed on the nonempty dyadic rectangles. -/
theorem vaughan_convolution_mean_le (Q X u : ℕ) (hX : 1 ≤ X) (hu : 1 ≤ u)
    (a b : ℕ → ℂ) (Y : (q : ℕ) → DirichletCharacter ℂ q → ℕ)
    (hY : ∀ q χ, Y q χ ≤ X)
    (ha : ∀ m, X/u < m → a m=0) {C : ℝ} (hC : 0 ≤ C)
    (henergy : ∀ M : ℕ, u ≤ M → M ≤ X/u →
      (∑ m ∈ Ioc 0 M, ‖a (M+m)‖^2)*(∑ n ∈ Ioc 0 (X/M), ‖b n‖^2) ≤
        C^2*M*(X/M : ℕ)*(1+Real.log X)^4) :
    primitiveWeightedSum Q (fun q χ =>
      ‖∑ m ∈ Ioc u X, a m*χ (m : ZMod q) *
        ∑ n ∈ Ioc 0 (Y q χ/m), b n*χ (n : ZMod q)‖) ≤
      32*C*(1+Real.log X)^5*(X+2*Q*X/Real.sqrt u+Q^2*Real.sqrt X) := by
  classical
  let D := Nat.clog 2 X
  let L := 1+Real.log X
  let T : ℝ := X+2*Q*X/Real.sqrt u+Q^2*Real.sqrt X
  have hL : 0 ≤ L := by dsimp [L]; have := Real.log_natCast_nonneg X; linarith
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hDX : X ≤ u*2^D := (Nat.le_pow_clog (by decide) X).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hsub : Ioc u X ⊆ Ioc u (u*2^D) := fun m hm =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2.trans hDX⟩
  let f := fun (q : ℕ) (χ : DirichletCharacter ℂ q) m =>
    a m*χ (m : ZMod q)*∑ n ∈ Ioc 0 (Y q χ/m), b n*χ (n : ZMod q)
  have hsum (q : ℕ) (χ : DirichletCharacter ℂ q) :
      ∑ m ∈ Ioc u X, f q χ m =
        ∑ j ∈ range D, ∑ m ∈ Ioc (u*2^j) (2*(u*2^j)), f q χ m := by
    rw [sum_subset hsub (fun m hm hm' => by
      have hmX : X<m := by
        have := (mem_Ioc.mp hm).1
        by_contra! h
        exact hm' (mem_Ioc.mpr ⟨this,h⟩)
      have h' : X/u<m := (Nat.div_le_self _ _).trans_lt hmX
      simp [f,ha m h'])]
    exact sum_Ioc_scaled_pow u D (f q χ)
  have hblock (j : ℕ) :
      primitiveWeightedSum Q (fun q χ => ‖∑ m ∈ Ioc (u*2^j) (2*(u*2^j)), f q χ m‖) ≤
        16*C*L^4*T := by
    let M := u*2^j
    by_cases hm : M ≤ X/u
    · have huM : u ≤ M := Nat.le_mul_of_pos_right _ (by positivity)
      have hM0 : 0 < M := by omega
      have hu0 : 0 < u := by omega
      have hMX : M ≤ X := hm.trans (Nat.div_le_self _ _)
      have hmu := (Nat.le_div_iff_mul_le hu0).mp hm
      have hN : u ≤ X/M := (Nat.le_div_iff_mul_le hM0).mpr (by simpa [mul_comm] using hmu)
      have hMN : M*(X/M) ≤ X := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
      have hY' (q) (χ : DirichletCharacter ℂ q) : Y q χ < M*(X/M+1) := by
        refine (hY q χ).trans_lt ?_
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul hM0).mp (Nat.lt_succ_self _)
      exact vaughan_convolution_block_le Q X u M (X/M) hu huM hN hMX (Nat.div_le_self _ _)
        hMN a b Y hY' hC (henergy M huM hm)
    · have hz (q) (χ : DirichletCharacter ℂ q) :
          (∑ m ∈ Ioc M (2*M), f q χ m)=0 := by
        refine sum_eq_zero fun m hm' => ?_
        have h : X/u<m := (lt_of_not_ge hm).trans ((mem_Ioc.mp hm').1)
        simp [f,ha m h]
      have : primitiveWeightedSum Q (fun q χ => ‖∑ m ∈ Ioc M (2*M), f q χ m‖)=0 := by
        simp [primitiveWeightedSum,hz]
      change primitiveWeightedSum Q (fun q χ => ‖∑ m ∈ Ioc M (2*M), f q χ m‖) ≤ _
      rw [this]
      positivity
  change primitiveWeightedSum Q (fun q χ => ‖∑ m ∈ Ioc u X,f q χ m‖) ≤ _
  simp_rw [hsum]
  calc
    _ ≤ primitiveWeightedSum Q (fun q χ =>
        ∑ j ∈ range D, ‖∑ m ∈ Ioc (u*2^j) (2*(u*2^j)),f q χ m‖) :=
      primitiveWeightedSum_mono (fun _ _ _ _ => norm_sum_le _ _)
    _ = _ := primitiveWeightedSum_sum _ _ _
    _ ≤ ∑ j ∈ range D, 16*C*L^4*T := sum_le_sum fun j _ => hblock j
    _ = D*(16*C*L^4*T) := by simp [sum_const,nsmul_eq_mul]
    _ ≤ 2*L*(16*C*L^4*T) := mul_le_mul_of_nonneg_right
      (by have h := clog_levels_le_log hX; change (D:ℝ)+1≤2*L at h; linarith) (by positivity)
    _ = _ := by dsimp [L,T]; ring

end TruthMines.Core.NumberTheory.Analytic
