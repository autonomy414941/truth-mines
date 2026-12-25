module

public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.VaughanBilinear
public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.PolyaVinogradov
public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.Vinogradov

/-!
# Vaughan's basic mean-value theorem

The maximal primitive-character mean is estimated using the exact Vaughan identity,
Pólya–Vinogradov, Chebyshev, and a maximal bilinear large sieve. The cutoff choice balances
all three conductor ranges and gives the classical exponent (5/6) and fifth logarithmic power.

Reference: R. C. Vaughan, lecture notes on the Bombieri–Vinogradov theorem, p. 5 and
pp. 20–22 (https://personal.science.psu.edu/rcv4/Bombieri.pdf).
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Finset ArithmeticFunction LargeSieve
open scoped ArithmeticFunction.Moebius

private theorem primitive_weight_mass_le (Q : ℕ) :
    primitiveWeightedSum Q (fun _ _ => 1) ≤ (Q:ℝ)^2 := by
  classical
  rw [primitiveWeightedSum_eq]
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (q : ℝ) := by
      refine sum_le_sum fun q hq => ?_
      have hq0 : 0 < q := (mem_Icc.mp hq).1
      have : NeZero q := ⟨hq0.ne'⟩
      have hp : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
      have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
      rw [sum_const,nsmul_eq_mul,mul_one]
      calc
        _ ≤ (q / q.totient : ℝ) * q.totient := by
          gcongr
          exact_mod_cast (card_filter_le (s := (univ : Finset (DirichletCharacter ℂ q))) (fun χ => χ.IsPrimitive)).trans_eq (by simpa using hc)
        _ = q := by field_simp
    _ ≤ ∑ q ∈ Icc 1 Q, (Q : ℝ) :=
      sum_le_sum fun q hq => by exact_mod_cast (mem_Icc.mp hq).2
    _ = _ := by simp [Nat.card_Icc,sum_const,nsmul_eq_mul,pow_two]

private theorem sixth_root_identities {X : ℝ} (hX : 1 ≤ X) :
    ∃ c : ℝ, 1 ≤ c ∧ c^6 = X ∧ c^5 = X^(5/6:ℝ) ∧ c^3 = Real.sqrt X := by
  let c := X^(1/6:ℝ)
  have h0 : 0 ≤ X := by linarith
  have hc : 1 ≤ c := Real.one_le_rpow hX (by norm_num)
  have h6 : c^6=X := by
    dsimp [c]
    rw [← Real.rpow_natCast,← Real.rpow_mul h0]
    norm_num
  have h5 : c^5=X^(5/6:ℝ) := by
    dsimp [c]
    rw [← Real.rpow_natCast,← Real.rpow_mul h0]
    congr 1
    norm_num
  have h3 : c^3=Real.sqrt X := by
    have he : (c^3)^2=X := by rw [← h6]; ring
    rw [← he,Real.sqrt_sq (by positivity)]
  exact ⟨c,hc,h6,h5,h3⟩

private theorem exists_vaughan_cutoff (Q X : ℕ) (hQ : 1 ≤ Q) (hX : 2 ≤ X)
    (hQX : Q^2 ≤ X) :
    ∃ u : ℕ, 1 ≤ u ∧ u^3 ≤ X ∧ Q^2*u ≤ X ∧
      (Q:ℝ)^2*Real.sqrt Q*u ≤ Q*(X:ℝ)^(5/6:ℝ) ∧
      (Q:ℝ)*X/Real.sqrt u ≤ 2*(X+Q*(X:ℝ)^(5/6:ℝ)+Q^2*Real.sqrt X) := by
  obtain ⟨c,hc,h6,h5,h3⟩ := sixth_root_identities (show (1:ℝ)≤X by exact_mod_cast (show 1≤X by omega))
  have hQ1 : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hQ0 : (0:ℝ)<Q := by linarith
  have hX1 : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hQX' : (Q:ℝ)^2≤X := by exact_mod_cast hQX
  let t : ℝ := min ((Q:ℝ)^2) (min (c^2) (X/(Q:ℝ)^2))
  have ht : 1 ≤ t := by
    refine le_min (by nlinarith) (le_min (by nlinarith) ?_)
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using hQX')
  let u := ⌊t⌋₊
  have hu : 1 ≤ u := (Nat.le_floor_iff (by linarith : 0≤t)).mpr (by simpa)
  have hu0 : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  have hut : (u:ℝ)≤t := Nat.floor_le (by linarith)
  have htu : t≤2*(u:ℝ) := by
    have hlt := Nat.lt_floor_add_one t
    have hu' : (1:ℝ)≤u := by exact_mod_cast hu
    dsimp [u] at *
    linarith
  have huc : (u:ℝ)≤c^2 := hut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huu : u^3≤X := by
    have hpow := pow_le_pow_left₀ (by positivity : (0:ℝ)≤u) huc 3
    rw [← pow_mul] at hpow
    norm_num at hpow
    rw [h6] at hpow
    exact_mod_cast hpow
  have huq : (u:ℝ)≤X/(Q:ℝ)^2 := hut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have huq' := (le_div_iff₀ (by positivity : (0:ℝ)<(Q:ℝ)^2)).mp huq
  have hQQu : Q^2*u≤X := by exact_mod_cast (show (Q:ℝ)^2*u≤X by linarith)
  let S : ℝ := X+Q*c^5+Q^2*c^3
  have hS0 : 0≤S := by dsimp [S]; positivity
  refine ⟨u,hu,huu,hQQu,?_,?_⟩
  · rw [← h5]
    by_cases hQc : (Q:ℝ)≤c^2
    · have hsq : Real.sqrt Q ≤ c := (Real.sqrt_le_iff).mpr ⟨by linarith,hQc⟩
      calc
        _ = Q*Q*Real.sqrt Q*u := by ring
        _ ≤ Q*c^2*c*c^2 := by gcongr
        _ = _ := by ring
    · have hsq : c ≤ Real.sqrt Q :=
        Real.le_sqrt_of_sq_le (le_of_not_ge hQc)
      calc
        _ = ((u:ℝ)*Q^2)*Real.sqrt Q := by ring
        _ ≤ X*Real.sqrt Q := by gcongr
        _ = c*Real.sqrt Q*c^5 := by rw [← h6]; ring
        _ ≤ Real.sqrt Q*Real.sqrt Q*c^5 := by gcongr
        _ = _ := by rw [Real.mul_self_sqrt (by positivity)]
  · rw [← h5,← h3]
    change (Q:ℝ)*X/Real.sqrt u ≤ 2*S
    have hfactor : ∃ b : ℝ, 0≤b ∧ b≤S ∧ ((Q:ℝ)*X)^2=b^2*t := by
      rcases min_choice ((Q:ℝ)^2) (min (c^2) (X/(Q:ℝ)^2)) with h | h
      · refine ⟨X,by positivity,?_,?_⟩
        · dsimp [S]; linarith [show 0≤(Q:ℝ)*c^5 by positivity,show 0≤(Q:ℝ)^2*c^3 by positivity,show 0≤(X:ℝ) by positivity]
        · rw [show t=(Q:ℝ)^2 from h]
          ring
      · rcases min_choice (c^2) (X/(Q:ℝ)^2) with h' | h'
        · refine ⟨Q*c^5,by positivity,?_,?_⟩
          · dsimp [S]; linarith [show 0≤(Q:ℝ)*c^5 by positivity,show 0≤(Q:ℝ)^2*c^3 by positivity,show 0≤(X:ℝ) by positivity]
          · rw [show t=c^2 from h.trans h',← h6]
            ring
        · refine ⟨Q^2*c^3,by positivity,?_,?_⟩
          · dsimp [S]; linarith [show 0≤(Q:ℝ)*c^5 by positivity,show 0≤(Q:ℝ)^2*c^3 by positivity,show 0≤(X:ℝ) by positivity]
          · rw [show t=X/(Q:ℝ)^2 from h.trans h',← h6]
            field_simp
    obtain ⟨b,hb0,hbS,hb⟩ := hfactor
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hu0)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [hb,mul_pow,mul_pow,Real.sq_sqrt hu0.le]
    calc
      _ ≤ S^2*(2*u) := mul_le_mul (pow_le_pow_left₀ hb0 hbS 2) htu (by linarith) (sq_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg S) hu0.le]


private theorem log_two_mul_le {M X : ℕ} (hM : 0 < M) (hMX : M ≤ X) :
    Real.log (2*M : ℕ) ≤ 1+Real.log X := by
  have h : Real.log (M:ℝ) ≤ Real.log (X:ℝ) :=
    Real.log_le_log (by exact_mod_cast hM) (by exact_mod_cast hMX)
  have ht : Real.log 2 ≤ 1 := by
    have h' := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h'
    exact h'
  push_cast
  rw [Real.log_mul (by norm_num) (by exact_mod_cast hM.ne')]
  linarith

private theorem typeI_energy (u X M N : ℕ) (hM : 1 ≤ M) (hMX : M ≤ X) :
    (∑ m ∈ Ioc 0 M, ‖(vaughanLinearCoeff u u (M+m):ℂ)‖^2)*
      (∑ _n ∈ Ioc 0 N, ‖(1:ℂ)‖^2) ≤
      (1:ℝ)^2*M*N*(1+Real.log X)^4 := by
  let L := 1+Real.log X
  have hL : 1 ≤ L := by dsimp [L]; have := Real.log_natCast_nonneg X; linarith
  have hA : ∑ m ∈ Ioc 0 M, ‖(vaughanLinearCoeff u u (M+m):ℂ)‖^2 ≤ M*L^2 := by
    calc
      _ ≤ ∑ m ∈ Ioc 0 M, L^2 := by
        refine sum_le_sum fun m hm => ?_
        have hm' := mem_Ioc.mp hm
        rw [Complex.norm_real,Real.norm_eq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ((abs_vaughanLinearCoeff_le u u (M+m)).trans ?_) 2
        exact (Real.log_le_log (by exact_mod_cast (show 0<M+m by omega))
          (by exact_mod_cast (show M+m≤2*M by omega))).trans (log_two_mul_le (by omega) hMX)
      _ = _ := by simp [sum_const,nsmul_eq_mul]
  simp only [norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.sub_zero]
  have hL2 : L^2 ≤ L^4 := by
    have h : 1 ≤ L^2 := by nlinarith
    calc
      L^2 = L^2*1 := by ring
      _ ≤ L^2*L^2 := mul_le_mul_of_nonneg_left h (sq_nonneg L)
      _ = _ := by ring
  calc
    _ ≤ M*L^2*N := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = M*N*L^2 := by ring
    _ ≤ M*N*L^4 := mul_le_mul_of_nonneg_left hL2 (by positivity)
    _ = _ := by dsimp [L]; ring

private noncomputable def cappedMangoldt (X u m : ℕ) : ℂ :=
  if m≤X/u then (Λ m:ℂ) else 0

private theorem typeII_energy (u X M N : ℕ) (hM : 1 ≤ M) (hMX : M ≤ X) (hNX : N ≤ X) :
    (∑ m ∈ Ioc 0 M, ‖cappedMangoldt X u (M+m)‖^2)*
      (∑ n ∈ Ioc 0 N, ‖(vaughanBilinearCoeff u n:ℂ)‖^2) ≤
      (4:ℝ)^2*M*N*(1+Real.log X)^4 := by
  let L := 1+Real.log X
  have hL : 0 ≤ L := by dsimp [L]; have := Real.log_natCast_nonneg X; linarith
  have hA : ∑ m ∈ Ioc 0 M, ‖cappedMangoldt X u (M+m)‖^2 ≤ 12*M*L := by
    calc
      _ ≤ ∑ m ∈ Ioc 0 M, Λ (M+m)^2 := by
        refine sum_le_sum fun m _ => ?_
        unfold cappedMangoldt
        split_ifs
        · simp [Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
        · simp
      _ = ∑ m ∈ Ioc M (2*M), Λ m^2 := by
        refine sum_nbij (fun m=>M+m) (fun m hm=>?_) (fun i _ j _ hij=>?_)
          (fun m hm=>?_) (fun _ _=>rfl)
        · have := mem_Ioc.mp hm
          exact mem_Ioc.mpr ⟨by omega,by omega⟩
        · change M+i=M+j at hij
          omega
        · have := mem_Ioc.mp hm
          refine ⟨m-M,mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
          change M+(m-M)=m
          omega
      _ ≤ ∑ m ∈ Ioc 0 (2*M), Λ m^2 :=
        sum_le_sum_of_subset_of_nonneg (fun m hm => mem_Ioc.mpr
          ⟨by have := (mem_Ioc.mp hm).1; omega,(mem_Ioc.mp hm).2⟩)
          (fun _ _ _=>sq_nonneg _)
      _ ≤ 5.4*(2*M:ℕ)*Real.log (2*M : ℕ) := sum_vonMangoldt_sq_le (2*M)
      _ ≤ 12*M*L := by
        have hlog := log_two_mul_le (by omega : 0<M) hMX
        push_cast at hlog
        change Real.log (2*M:ℝ) ≤ L at hlog
        push_cast
        calc
          _ ≤ 5.4*(2*M)*L := by gcongr
          _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg M) hL]
  have hB : ∑ n ∈ Ioc 0 N, ‖(vaughanBilinearCoeff u n:ℂ)‖^2 ≤ N*L^3 := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 N, (n.divisors.card:ℝ)^2 := by
        refine sum_le_sum fun n _=>?_
        rw [Complex.norm_real,Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_vaughanBilinearCoeff_le u n) 2
      _ ≤ N*(1+Real.log N)^3 := sum_card_divisors_sq_le N
      _ ≤ _ := by
        by_cases hN : N=0
        · simp [hN]
        · have hlog : Real.log (N:ℝ) ≤ Real.log (X:ℝ) :=
            Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hN)) (by exact_mod_cast hNX)
          dsimp [L]
          gcongr
  have hB0 : 0 ≤ ∑ n ∈ Ioc 0 N, ‖(vaughanBilinearCoeff u n:ℂ)‖^2 :=
    sum_nonneg fun _ _=>sq_nonneg _
  calc
    _ ≤ (12*M*L)*(N*L^3) := mul_le_mul hA hB hB0 (by positivity)
    _ ≤ (4:ℝ)^2*M*N*L^4 := by nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N)) (pow_nonneg hL 4)]

private noncomputable def mangoldtCharacterSum {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 y, (Λ n:ℂ)*χ (n:ZMod q)

private theorem large_Q_mean_le (Q X : ℕ) (hQ : 1 ≤ Q) (hX : 1 ≤ X) (hQX : X ≤ Q^2)
    (Y : (q : ℕ) → DirichletCharacter ℂ q → ℕ) (hY : ∀ q χ, Y q χ ≤ X) :
    primitiveWeightedSum Q (fun q χ => ‖mangoldtCharacterSum χ (Y q χ)‖) ≤
      48*(Q:ℝ)^2*Real.sqrt X*(1+Real.log X)^2 := by
  let L := 1+Real.log X
  have hL : 1≤L := by dsimp [L]; have := Real.log_natCast_nonneg X; linarith
  have hQ1 : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hXQ : (X:ℝ)≤(Q:ℝ)^2 := by exact_mod_cast hQX
  have h := maximal_bilinear_large_sieve Q 0 0 1 X (by norm_num) hX (fun _=>1)
    (fun n=> (Λ n:ℂ)) Y
  have hsum (q) (χ : DirichletCharacter ℂ q) :
      (∑ m ∈ Ioc 0 1, ∑ n ∈ Ioc 0 X, if (0+m)*(0+n)≤Y q χ then
        (1:ℂ)*(Λ n:ℂ)*χ (((0+m)*(0+n):ℕ):ZMod q) else 0) =
      mangoldtCharacterSum χ (Y q χ) := by
    rw [show Ioc 0 1 = {1} from rfl,sum_singleton]
    simp only [zero_add,one_mul,mangoldtCharacterSum]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _=>rfl
    ext n
    simp only [mem_filter,mem_Ioc]
    have := hY q χ
    omega
  simp_rw [hsum] at h
  simp only [Nat.clog_one_right,Nat.cast_zero,zero_add,mul_one,show Ioc 0 1={1} from rfl,
    sum_singleton,norm_one,one_pow] at h
  let E := ∑ n ∈ Ioc 0 X, ‖(Λ n:ℂ)‖^2
  have hE : E≤6*X*L := by
    simp only [E,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
    refine (sum_vonMangoldt_sq_le X).trans ?_
    dsimp [L]
    nlinarith [mul_nonneg (Nat.cast_nonneg X) (Real.log_natCast_nonneg X)]
  have hs : Real.sqrt ((1+(Q:ℝ)^2)*(X+(Q:ℝ)^2)*E) ≤
      6*(Q:ℝ)^2*Real.sqrt X*L := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (2*(Q:ℝ)^2)*(2*(Q:ℝ)^2)*(6*X*L) := by gcongr <;> nlinarith
      _ = 24*((Q:ℝ)^4*X)*L := by ring
      _ ≤ 24*((Q:ℝ)^4*X)*L^2 := by
        have hL2 : L≤L^2 := by nlinarith
        gcongr
      _ ≤ 36*((Q:ℝ)^4*X)*L^2 := by gcongr; norm_num
      _ = _ := by ring
  simp only [Nat.cast_one] at h
  change primitiveWeightedSum Q (fun q χ => ‖mangoldtCharacterSum χ (Y q χ)‖) ≤
    4*((Nat.clog 2 X:ℝ)+1)*Real.sqrt ((1+(Q:ℝ)^2)*(X+(Q:ℝ)^2)*E) at h
  refine h.trans ?_
  have hc := clog_levels_le_log hX
  calc
    _ ≤ 4*(2*L)*(6*(Q:ℝ)^2*Real.sqrt X*L) := by gcongr
    _ = _ := by dsimp [L]; ring


private noncomputable def shortLinear {q : ℕ} (χ : DirichletCharacter ℂ q)
    (u y : ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Ioc 0 y with m≤u, a m*χ (m:ZMod q)*∑ n ∈ Ioc 0 (y/m), b n*χ (n:ZMod q)

private noncomputable def longConvolution {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X u y : ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Ioc u X, a m*χ (m:ZMod q)*∑ n ∈ Ioc 0 (y/m), b n*χ (n:ZMod q)

private theorem convolution_extend {q X u y : ℕ} (hy : y≤X) (χ : DirichletCharacter ℂ q)
    (a b : ℕ → ℂ) :
    (∑ m ∈ Ioc u y, a m*χ (m:ZMod q)*∑ n ∈ Ioc 0 (y/m), b n*χ (n:ZMod q)) =
      longConvolution χ X u y a b := by
  refine sum_subset (fun m hm => mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2.trans hy⟩)
    (fun m hm hm' => ?_)
  have h : y<m := by
    have hm0 := (mem_Ioc.mp hm).1
    by_contra! hle
    exact hm' (mem_Ioc.mpr ⟨hm0,hle⟩)
  simp [Nat.div_eq_of_lt h]

private theorem vaughan_character_identity {q X u y : ℕ} (hu : 1≤u) (hy : y≤X)
    (χ : DirichletCharacter ℂ q) :
    mangoldtCharacterSum χ y =
      (∑ n ∈ Ioc 0 y with n≤u, (Λ n:ℂ)*χ (n:ZMod q)) +
      shortLinear χ u y (fun n => (μ n:ℂ)) (fun n => (Real.log n:ℂ)) -
      shortLinear χ u y (fun n => (vaughanLinearCoeff u u n:ℂ)) (fun _ => 1) -
      longConvolution χ X u y (fun n => (vaughanLinearCoeff u u n:ℂ)) (fun _ => 1) +
      longConvolution χ X u y (cappedMangoldt X u) (fun n => (vaughanBilinearCoeff u n:ℂ)) := by
  classical
  have hv := sum_vonMangoldt_mul_eq u u y (fun n => χ (n:ZMod q))
  have h1 :
      (∑ d ∈ Ioc 0 y with d≤u,(μ d:ℂ)*∑ m ∈ Ioc 0 (y/d), (Real.log m:ℂ)*χ ((d*m:ℕ):ZMod q)) =
      shortLinear χ u y (fun n=> (μ n:ℂ)) (fun n=> (Real.log n:ℂ)) := by
    unfold shortLinear
    refine sum_congr rfl fun d _=>?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun m _=>?_
    rw [Nat.cast_mul,map_mul]
    ring
  let c := fun n => (vaughanLinearCoeff u u n:ℂ)
  let f := fun m => c m*χ (m:ZMod q)*∑ n ∈ Ioc 0 (y/m), (1:ℂ)*χ (n:ZMod q)
  have h2 :
      (∑ k ∈ Ioc 0 y with k≤u*u, c k*∑ n ∈ Ioc 0 (y/k), χ ((k*n:ℕ):ZMod q)) =
      shortLinear χ u y c (fun _=>1) + longConvolution χ X u y c (fun _=>1) := by
    calc
      _ = ∑ k ∈ Ioc 0 y, f k := by
        rw [sum_filter]
        refine sum_congr rfl fun k _=>?_
        dsimp [f]
        by_cases hk : k≤u*u
        · rw [ite_eq_left hk,mul_sum,mul_sum]
          refine sum_congr rfl fun n _=>?_
          rw [Nat.cast_mul,map_mul]
          ring
        · have hzero : c k=0 := by
            simp [c,vaughanLinearCoeff_eq_zero (show u*u<k by omega)]
          simp [hk,hzero]
      _ = (∑ k ∈ Ioc 0 y with k≤u,f k) +
          ∑ k ∈ Ioc 0 y with ¬k≤u,f k := by
        rw [sum_filter_add_sum_filter_not]
      _ = _ := by
        have hs : (Ioc 0 y).filter (fun k=> ¬k≤u) = Ioc u y := by
          ext k
          simp only [mem_filter,mem_Ioc,not_le]
          omega
        rw [hs]
        exact congrArg (fun z => shortLinear χ u y c (fun _=>1)+z)
          (convolution_extend hy χ c (fun _=>1))
  let b := fun n => (vaughanBilinearCoeff u n:ℂ)
  have h3 :
      (∑ m ∈ Ioc 0 y with u<m, (Λ m:ℂ)*
        ∑ k ∈ Ioc 0 (y/m) with u<k,b k*χ ((m*k:ℕ):ZMod q)) =
      longConvolution χ X u y (cappedMangoldt X u) b := by
    have hs : (Ioc 0 y).filter (fun m=>u<m) = Ioc u y := by
      ext m
      simp only [mem_filter,mem_Ioc]
      omega
    rw [hs]
    calc
      _ = ∑ m ∈ Ioc u y, (Λ m:ℂ)*χ (m:ZMod q)*∑ k ∈ Ioc 0 (y/m),b k*χ (k:ZMod q) := by
        refine sum_congr rfl fun m _=>?_
        rw [sum_filter,mul_sum,mul_sum]
        refine sum_congr rfl fun k _=>?_
        by_cases hk : u<k
        · rw [ite_eq_left hk,Nat.cast_mul,map_mul]
          ring
        · have hzero : b k=0 := by simp [b,vaughanBilinearCoeff_eq_zero (by omega : k≤u)]
          simp [hk,hzero]
      _ = ∑ m ∈ Ioc u y, cappedMangoldt X u m*χ (m:ZMod q)*
          ∑ k ∈ Ioc 0 (y/m),b k*χ (k:ZMod q) := by
        refine sum_congr rfl fun m hm=>?_
        by_cases h : m≤X/u
        · simp [cappedMangoldt,h]
        · have hm0 : 0<m := by have := (mem_Ioc.mp hm).1; omega
          have hmul : X<m*u := (Nat.div_lt_iff_lt_mul (by omega : 0<u)).mp (by omega)
          have hdiv : y/m<u := (Nat.div_lt_iff_lt_mul hm0).mpr (by rw [mul_comm]; exact hy.trans_lt hmul)
          have hzero : ∑ k ∈ Ioc 0 (y/m),b k*χ (k:ZMod q)=0 := by
            refine sum_eq_zero fun k hk=>?_
            simp [b,vaughanBilinearCoeff_eq_zero (by have := (mem_Ioc.mp hk).2; omega : k≤u)]
          simp [cappedMangoldt,h,hzero]
      _ = _ := convolution_extend hy χ (cappedMangoldt X u) b
  change mangoldtCharacterSum χ y = _ at hv
  rw [hv,h1,h2,h3]
  ring


private theorem log_nat_le {n X : ℕ} (h : n≤X) : Real.log n≤Real.log X := by
  by_cases hn : n=0
  · simpa [hn] using Real.log_natCast_nonneg X
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) (by exact_mod_cast h)

private theorem norm_filtered_short_le (u y : ℕ) (f : ℕ → ℂ) {B : ℝ} (hB : 0≤B)
    (hf : ∀ m ∈ (Ioc 0 y).filter (fun m=>m≤u), ‖f m‖≤B) :
    ‖∑ m ∈ Ioc 0 y with m≤u,f m‖ ≤ u*B := by
  have hs : (Ioc 0 y).filter (fun m=>m≤u) ⊆ Ioc 0 u := fun m hm =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hm).1).1,(mem_filter.mp hm).2⟩
  calc
    _ ≤ ∑ m ∈ Ioc 0 y with m≤u, ‖f m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Ioc 0 y with _m≤u,B := sum_le_sum hf
    _ ≤ ∑ _m ∈ Ioc 0 u,B := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>hB)
    _ = _ := by simp [sum_const,nsmul_eq_mul]

private theorem norm_mangoldt_initial_le {q X : ℕ} (χ : DirichletCharacter ℂ q)
    (u y : ℕ) (hy : y≤X) :
    ‖∑ n ∈ Ioc 0 y with n≤u,(Λ n:ℂ)*χ (n:ZMod q)‖ ≤ u*(1+Real.log X) := by
  apply norm_filtered_short_le u y _ (by have := Real.log_natCast_nonneg X; linarith)
  intro n hn
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
  have h := (mem_Ioc.mp (mem_filter.mp hn).1).2.trans hy
  calc
    _ ≤ Λ n*1 := mul_le_mul_of_nonneg_left (χ.norm_le_one _) vonMangoldt_nonneg
    _ ≤ _ := by
      rw [mul_one]
      linarith [vonMangoldt_le_log (n:=n),log_nat_le h]

private theorem norm_mangoldt_trivial_le {q X : ℕ} (χ : DirichletCharacter ℂ q)
    (y : ℕ) (hy : y≤X) : ‖mangoldtCharacterSum χ y‖ ≤ X*(1+Real.log X) := by
  have h := norm_mangoldt_initial_le (X:=X) χ X y hy
  have hs : (Ioc 0 y).filter (fun n=>n≤X)=Ioc 0 y := by
    ext n
    simp only [mem_filter,mem_Ioc]
    omega
  rw [hs] at h
  exact h

private theorem norm_short_moebius_le {q Q X : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 1<q)
    (hqQ : q≤Q) (hqX : q≤X) (u y : ℕ) (hy : y≤X) :
    ‖shortLinear χ u y (fun n=> (μ n:ℂ)) (fun n=> (Real.log n:ℂ))‖ ≤
      12*u*Real.sqrt Q*(1+Real.log X)^2 := by
  let L := 1+Real.log X
  have hL : 1≤L := by dsimp [L]; have := Real.log_natCast_nonneg X; linarith
  have hlogq : 1+Real.log q≤L := by dsimp [L]; linarith [log_nat_le hqX]
  have h := norm_filtered_short_le u y
    (fun m => (μ m:ℂ)*χ (m:ZMod q)*
      ∑ n ∈ Ioc 0 (y/m), (Real.log n:ℂ)*χ (n:ZMod q))
    (B:=12*Real.sqrt Q*L^2) (by positivity) ?_
  · simpa [shortLinear,L,mul_assoc,mul_comm,mul_left_comm] using h
  · intro m hm
    have hmμ : ‖(μ m:ℂ)‖≤1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast abs_moebius_le_one
    have hp := norm_primitive_character_log_sum_le χ hχ hq (y/m)
    have hlog : Real.log (y/m : ℕ)≤L := by dsimp [L]; linarith [log_nat_le ((Nat.div_le_self y m).trans hy)]
    rw [norm_mul,norm_mul]
    calc
      _ ≤ 1*1*(12*Real.sqrt q*(1+Real.log q)*Real.log (y/m:ℕ)) := by
        exact mul_le_mul (mul_le_mul hmμ (χ.norm_le_one _) (norm_nonneg _) (by norm_num)) hp
          (norm_nonneg _) (by norm_num)
      _ ≤ 12*Real.sqrt Q*L*L := by
        simp only [one_mul]
        gcongr
      _ = _ := by ring

private theorem norm_short_vaughan_le {q Q X : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 1<q)
    (hqQ : q≤Q) (hqX : q≤X) (u y : ℕ) (hy : y≤X) :
    ‖shortLinear χ u y (fun n=> (vaughanLinearCoeff u u n:ℂ)) (fun _=>1)‖ ≤
      12*u*Real.sqrt Q*(1+Real.log X)^2 := by
  let L := 1+Real.log X
  have hL : 1≤L := by dsimp [L]; have := Real.log_natCast_nonneg X; linarith
  have hlogq : 1+Real.log q≤L := by dsimp [L]; linarith [log_nat_le hqX]
  have h := norm_filtered_short_le u y
    (fun m => (vaughanLinearCoeff u u m:ℂ)*χ (m:ZMod q)*
      ∑ n ∈ Ioc 0 (y/m), (1:ℂ)*χ (n:ZMod q))
    (B:=12*Real.sqrt Q*L^2) (by positivity) ?_
  · simpa [shortLinear,L,mul_assoc,mul_comm,mul_left_comm] using h
  · intro m hm
    have hmX := (mem_Ioc.mp (mem_filter.mp hm).1).2.trans hy
    have hc : ‖(vaughanLinearCoeff u u m:ℂ)‖≤L := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      refine (abs_vaughanLinearCoeff_le u u m).trans ?_
      dsimp [L]
      linarith [log_nat_le hmX]
    have hp := norm_primitive_character_interval_le χ hχ hq 0 (y/m)
    rw [norm_mul,norm_mul]
    simp only [one_mul]
    calc
      _ ≤ L*1*(12*Real.sqrt q*(1+Real.log q)) :=
        mul_le_mul (mul_le_mul hc (χ.norm_le_one _) (norm_nonneg _) (by linarith)) hp
          (norm_nonneg _) (by positivity)
      _ ≤ L*(12*Real.sqrt Q*L) := by
        simp only [mul_one]
        gcongr
      _ = _ := by ring

private theorem primitive_weight_one_le (Q : ℕ) (hQ : 1≤Q) :
    primitiveWeightedSum Q (fun q _ => if q=1 then 1 else 0) ≤ 1 := by
  classical
  have h : primitiveWeightedSum Q (fun q _ => if q=1 then 1 else 0) =
      primitiveWeightedSum 1 (fun _ _=>1) := by
    rw [primitiveWeightedSum_eq,primitiveWeightedSum_eq]
    rw [sum_eq_single 1]
    · simp
    · intro q _ hq
      simp [hq]
    · intro h
      exact (h (mem_Icc.mpr ⟨le_rfl,hQ⟩)).elim
  rw [h]
  simpa using primitive_weight_mass_le 1

private theorem primitive_constant_le (Q : ℕ) {c : ℝ} (hc : 0≤c) :
    primitiveWeightedSum Q (fun _ _=>c) ≤ c*(Q:ℝ)^2 := by
  have h : primitiveWeightedSum Q (fun _ _=>c) =
      c*primitiveWeightedSum Q (fun _ _=>1) := by
    simpa only [mul_one] using primitiveWeightedSum_mul Q c (fun _ _=>1)
  rw [h]
  exact mul_le_mul_of_nonneg_left (primitive_weight_mass_le Q) hc

private theorem primitive_one_term_le (Q : ℕ) (hQ : 1≤Q) {c : ℝ} (hc : 0≤c) :
    primitiveWeightedSum Q (fun q _=>if q=1 then c else 0) ≤ c := by
  have h : primitiveWeightedSum Q (fun q _=>if q=1 then c else 0) =
      c*primitiveWeightedSum Q (fun q _=>if q=1 then 1 else 0) := by
    rw [← primitiveWeightedSum_mul]
    congr 1
    funext q χ
    split_ifs <;> simp
  rw [h]
  exact (mul_le_mul_of_nonneg_left (primitive_weight_one_le Q hQ) hc).trans_eq (mul_one c)


private theorem small_Q_mean_le (Q X : ℕ) (hQ : 1≤Q) (hX : 2≤X)
    (hQX : Q^2≤X) (Y : (q : ℕ) → DirichletCharacter ℂ q → ℕ)
    (hY : ∀ q χ, Y q χ≤X) :
    primitiveWeightedSum Q (fun q χ=>‖mangoldtCharacterSum χ (Y q χ)‖) ≤
      1200*(1+Real.log X)^5*(X+Q*(X:ℝ)^(5/6:ℝ)+Q^2*Real.sqrt X) := by
  classical
  obtain ⟨u,hu,hu3,huQ,hpv,hInv⟩ := exists_vaughan_cutoff Q X hQ hX hQX
  let L := 1+Real.log X
  let S : ℝ := X+Q*(X:ℝ)^(5/6:ℝ)+Q^2*Real.sqrt X
  let T : ℝ := X+2*Q*X/Real.sqrt u+Q^2*Real.sqrt X
  have hL : 1≤L := by dsimp [L]; have := Real.log_natCast_nonneg X; linarith
  have hS : 0≤S := by dsimp [S]; positivity
  have hT : 0≤T := by dsimp [T]; positivity
  have hXS : (X:ℝ)≤S := by dsimp [S]; linarith [show 0≤(Q:ℝ)*(X:ℝ)^(5/6:ℝ) by positivity,show 0≤(Q:ℝ)^2*Real.sqrt X by positivity]
  have hQS : (Q:ℝ)*(X:ℝ)^(5/6:ℝ)≤S := by dsimp [S]; linarith [show 0≤(X:ℝ) by positivity,show 0≤(Q:ℝ)^2*Real.sqrt X by positivity]
  have hTle : T≤6*S := by
    have hpart : (X:ℝ)+Q^2*Real.sqrt X≤S := by
      dsimp [S]
      linarith [show 0≤(Q:ℝ)*(X:ℝ)^(5/6:ℝ) by positivity]
    dsimp [T,S] at *
    rw [show 2*(Q:ℝ)*X/Real.sqrt u=2*((Q:ℝ)*X/Real.sqrt u) by ring]
    linarith
  have hQX' : Q≤X := (Nat.le_mul_self Q).trans (by simpa [pow_two] using hQX)
  have hu0 : 0<u := by omega
  have hu2 : u*u≤X/u := (Nat.le_div_iff_mul_le hu0).mpr (by simpa [pow_succ,pow_two,mul_assoc] using hu3)
  let F := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
    ‖longConvolution χ X u (Y q χ) (fun n=>(vaughanLinearCoeff u u n:ℂ)) (fun _=>1)‖
  let G := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
    ‖longConvolution χ X u (Y q χ) (cappedMangoldt X u) (fun n=>(vaughanBilinearCoeff u n:ℂ))‖
  have hF : primitiveWeightedSum Q F≤32*1*L^5*T :=
    vaughan_convolution_mean_le Q X u (by omega) hu
      (fun n=>(vaughanLinearCoeff u u n:ℂ)) (fun _=>1) Y hY
      (fun m hm=>by simp [vaughanLinearCoeff_eq_zero (hu2.trans_lt hm)])
      (C:=1) (by norm_num)
      (fun M hM hMX=>typeI_energy u X M (X/M) (hu.trans hM) (hMX.trans (Nat.div_le_self _ _)))
  have hG : primitiveWeightedSum Q G≤32*4*L^5*T :=
    vaughan_convolution_mean_le Q X u (by omega) hu
      (cappedMangoldt X u) (fun n=>(vaughanBilinearCoeff u n:ℂ)) Y hY
      (fun m hm=>by simp [cappedMangoldt,not_le.mpr hm])
      (C:=4) (by norm_num)
      (fun M hM hMX=>typeII_energy u X M (X/M) (hu.trans hM)
        (hMX.trans (Nat.div_le_self _ _)) (Nat.div_le_self _ _))
  let K : ℝ := u*L+24*u*Real.sqrt Q*L^2
  have hK : 0≤K := by dsimp [K]; positivity
  have hKQ : K*(Q:ℝ)^2≤X*L+24*Q*(X:ℝ)^(5/6:ℝ)*L^2 := by
    have huQ' : (Q:ℝ)^2*u≤X := by exact_mod_cast huQ
    calc
      _ = ((Q:ℝ)^2*u)*L+24*((Q:ℝ)^2*Real.sqrt Q*u)*L^2 := by dsimp [K]; ring
      _ ≤ X*L+24*((Q:ℝ)*(X:ℝ)^(5/6:ℝ))*L^2 := by
        exact add_le_add (mul_le_mul_of_nonneg_right huQ' (by linarith))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpv (by norm_num)) (sq_nonneg _))
      _ = _ := by ring
  have hpoint (q : ℕ) (hq : q∈Icc 1 Q) (χ : DirichletCharacter ℂ q)
      (hχ : χ.IsPrimitive) :
      ‖mangoldtCharacterSum χ (Y q χ)‖ ≤
        (if q=1 then (X:ℝ)*L else 0)+K+F q χ+G q χ := by
    have hqQ := (mem_Icc.mp hq).2
    by_cases hq1 : 1<q
    · have : NeZero q := ⟨by omega⟩
      have hi := norm_mangoldt_initial_le χ u (Y q χ) (hY q χ)
      have h1 := norm_short_moebius_le χ hχ hq1 hqQ (hqQ.trans hQX') u (Y q χ) (hY q χ)
      have h2 := norm_short_vaughan_le χ hχ hq1 hqQ (hqQ.trans hQX') u (Y q χ) (hY q χ)
      let I := ∑ n∈Ioc 0 (Y q χ) with n≤u,(Λ n:ℂ)*χ (n:ZMod q)
      let J := shortLinear χ u (Y q χ) (fun n=>(μ n:ℂ)) (fun n=>(Real.log n:ℂ))
      let H := shortLinear χ u (Y q χ) (fun n=>(vaughanLinearCoeff u u n:ℂ)) (fun _=>1)
      let V := longConvolution χ X u (Y q χ) (fun n=>(vaughanLinearCoeff u u n:ℂ)) (fun _=>1)
      let W := longConvolution χ X u (Y q χ) (cappedMangoldt X u) (fun n=>(vaughanBilinearCoeff u n:ℂ))
      have he : mangoldtCharacterSum χ (Y q χ)=I+J-H-V+W :=
        vaughan_character_identity hu (hY q χ) χ
      rw [he]
      calc
        _ ≤ ‖I+J-H-V‖+‖W‖ := norm_add_le _ _
        _ ≤ ‖I+J-H‖+‖V‖+‖W‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖I+J‖+‖H‖+‖V‖+‖W‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖I‖+‖J‖+‖H‖+‖V‖+‖W‖ := by gcongr; exact norm_add_le _ _
        _ ≤ u*L+12*u*Real.sqrt Q*L^2+12*u*Real.sqrt Q*L^2+F q χ+G q χ := by
          have eI : ‖I‖≤u*L := hi
          have eJ : ‖J‖≤12*u*Real.sqrt Q*L^2 := h1
          have eH : ‖H‖≤12*u*Real.sqrt Q*L^2 := h2
          change _ ≤ _ + ‖V‖ + ‖W‖
          gcongr
        _ = _ := by rw [ite_eq_right (show q≠1 by omega)]; dsimp [K]; ring
    · have h : q=1 := by have := (mem_Icc.mp hq).1; omega
      rw [ite_eq_left h]
      have hm := norm_mangoldt_trivial_le χ (Y q χ) (hY q χ)
      exact hm.trans (by have : 0≤F q χ := norm_nonneg _; have : 0≤G q χ := norm_nonneg _; linarith)
  have hL0 : 0≤L := by linarith
  have hL5 : L≤L^5 := by simpa using (pow_le_pow_right₀ hL (by norm_num : 1≤5))
  have hL25 : L^2≤L^5 := pow_le_pow_right₀ hL (by norm_num)
  calc
    _ ≤ primitiveWeightedSum Q (fun q χ=>
        (if q=1 then (X:ℝ)*L else 0)+K+F q χ+G q χ) := primitiveWeightedSum_mono hpoint
    _ = primitiveWeightedSum Q (fun q _=>if q=1 then (X:ℝ)*L else 0)+
        primitiveWeightedSum Q (fun _ _=>K)+primitiveWeightedSum Q F+primitiveWeightedSum Q G := by
      simp only [primitiveWeightedSum_add]
    _ ≤ X*L+K*(Q:ℝ)^2+32*1*L^5*T+32*4*L^5*T := by
      have hp := primitive_one_term_le Q hQ (c := (X:ℝ)*L) (by positivity)
      have hk := primitive_constant_le Q hK
      gcongr
    _ ≤ X*L+(X*L+24*Q*(X:ℝ)^(5/6:ℝ)*L^2)+32*1*L^5*(6*S)+32*4*L^5*(6*S) := by gcongr
    _ = 2*X*L+24*Q*(X:ℝ)^(5/6:ℝ)*L^2+960*S*L^5 := by ring
    _ ≤ 2*S*L^5+24*S*L^5+960*S*L^5 := by
      have e1 : 2*(X:ℝ)*L≤2*S*L^5 := by gcongr
      have e2 : 24*Q*(X:ℝ)^(5/6:ℝ)*L^2≤24*S*L^5 := by
        calc
          _ = 24*((Q:ℝ)*(X:ℝ)^(5/6:ℝ))*L^2 := by ring
          _ ≤ _ := by gcongr
      linarith
    _ ≤ 1200*L^5*S := by nlinarith [mul_nonneg hS (pow_nonneg hL0 5)]

open Classical in
/-- **Vaughan's Basic Mean Value Theorem.** The maximal primitive-character mean of the
actual von Mangoldt sums is bounded by an absolute constant times
`(X + Q X^(5/6) + Q² sqrt X) (1 + log (XQ))^5`. Independent per-character cutoffs
give the maximal form without introducing a separate supremum model. -/
theorem vaughan_basic_mean_value (Q X : ℕ) (hQ : 1≤Q) (hX : 2≤X)
    (Y : (q : ℕ) → DirichletCharacter ℂ q → ℕ) (hY : ∀ q χ, Y q χ≤X) :
    ∑ q∈Icc 1 Q, (q/q.totient:ℝ)*
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n∈Ioc 0 (Y q χ), (Λ n:ℂ)*χ (n:ZMod q)‖ ≤
      1200*(X+Q*(X:ℝ)^(5/6:ℝ)+Q^2*Real.sqrt X)*(1+Real.log ((X:ℝ)*Q))^5 := by
  classical
  rw [← primitiveWeightedSum_eq]
  change primitiveWeightedSum Q (fun q χ=>‖mangoldtCharacterSum χ (Y q χ)‖) ≤ _
  let L := 1+Real.log X
  let S : ℝ := X+Q*(X:ℝ)^(5/6:ℝ)+Q^2*Real.sqrt X
  have hL : 1≤L := by dsimp [L]; have := Real.log_natCast_nonneg X; linarith
  have hS : 0≤S := by dsimp [S]; positivity
  have hbound : primitiveWeightedSum Q (fun q χ=>‖mangoldtCharacterSum χ (Y q χ)‖) ≤
      1200*L^5*S := by
    rcases le_total (Q^2) X with h | h
    · exact small_Q_mean_le Q X hQ hX h Y hY
    · have h' := large_Q_mean_le Q X hQ (by omega) h Y hY
      have hS' : (Q:ℝ)^2*Real.sqrt X≤S := by
        dsimp [S]
        linarith [show 0≤(X:ℝ) by positivity,show 0≤(Q:ℝ)*(X:ℝ)^(5/6:ℝ) by positivity]
      have hL' : L^2≤L^5 := pow_le_pow_right₀ hL (by norm_num)
      calc
        _ ≤ 48*(Q:ℝ)^2*Real.sqrt X*L^2 := h'
        _ = 48*((Q:ℝ)^2*Real.sqrt X)*L^2 := by ring
        _ ≤ 48*S*L^5 := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hS (pow_nonneg (show 0≤L by linarith) 5)]
  have hlog : L≤1+Real.log ((X:ℝ)*Q) := by
    dsimp [L]
    rw [Real.log_mul (by positivity) (by exact_mod_cast (show Q≠0 by omega))]
    linarith [Real.log_natCast_nonneg Q]
  calc
    _ ≤ 1200*L^5*S := hbound
    _ = 1200*S*L^5 := by ring
    _ ≤ _ := by gcongr


open Classical in
/-- The same maximal mean for real conductor and height bounds, and real individual
prefix cutoffs, as in the classical statement. -/
theorem vaughan_basic_mean_value_real (Q X : ℝ) (hQ : 1≤Q) (hX : 2≤X)
    (Y : (q : ℕ) → DirichletCharacter ℂ q → ℝ)
    (hY : ∀ q χ, 0≤Y q χ ∧ Y q χ≤X) :
    ∑ q∈Icc 1 ⌊Q⌋₊, (q/q.totient:ℝ)*
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n∈Ioc 0 ⌊Y q χ⌋₊, (Λ n:ℂ)*χ (n:ZMod q)‖ ≤
      1200*(X+Q*X^(5/6:ℝ)+Q^2*Real.sqrt X)*(1+Real.log (X*Q))^5 := by
  have hQn : 1≤⌊Q⌋₊ := (Nat.le_floor_iff (by linarith : 0≤Q)).mpr (by simpa)
  have hXn : 2≤⌊X⌋₊ := (Nat.le_floor_iff (by linarith : 0≤X)).mpr (by simpa)
  have h := vaughan_basic_mean_value ⌊Q⌋₊ ⌊X⌋₊ hQn hXn
    (fun q χ=>⌊Y q χ⌋₊) (fun q χ=>Nat.floor_mono (hY q χ).2)
  have hQ' := Nat.floor_le (show 0≤Q by linarith)
  have hX' := Nat.floor_le (show 0≤X by linarith)
  have hQ1 : (1:ℝ)≤⌊Q⌋₊ := by exact_mod_cast hQn
  have hX1 : (1:ℝ)≤⌊X⌋₊ := by exact_mod_cast (show 1≤⌊X⌋₊ by omega)
  have hp : (⌊X⌋₊:ℝ)^(5/6:ℝ) ≤ X^(5/6:ℝ) :=
    Real.rpow_le_rpow (by positivity) hX' (by norm_num)
  have h1 : (⌊Q⌋₊:ℝ)*(⌊X⌋₊:ℝ)^(5/6:ℝ) ≤ Q*X^(5/6:ℝ) :=
    mul_le_mul hQ' hp (by positivity) (by linarith)
  have h2 : (⌊Q⌋₊:ℝ)^2*Real.sqrt (⌊X⌋₊:ℝ) ≤ Q^2*Real.sqrt X :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hQ' 2) (Real.sqrt_le_sqrt hX')
      (by positivity) (sq_nonneg _)
  have hs := add_le_add (add_le_add hX' h1) h2
  have hprod : (⌊X⌋₊:ℝ)*⌊Q⌋₊ ≤ X*Q :=
    mul_le_mul hX' hQ' (by positivity) (by linarith)
  have hprod1 : (1:ℝ) ≤ (⌊X⌋₊:ℝ)*⌊Q⌋₊ := by nlinarith
  have hlog := Real.log_le_log (show 0 < (⌊X⌋₊:ℝ)*⌊Q⌋₊ by linarith) hprod
  have hlog0 : 0 ≤ 1+Real.log ((⌊X⌋₊:ℝ)*⌊Q⌋₊) := by
    linarith [Real.log_nonneg hprod1]
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num))
    (pow_le_pow_left₀ hlog0 (by linarith) 5) (pow_nonneg hlog0 5) (by positivity))

end TruthMines.Core.NumberTheory.Analytic
