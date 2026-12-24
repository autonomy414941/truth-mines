module

public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.ConductorMean
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.PSeries

/-!
# High-conductor mean in the Bombieri argument

Partial summation of Vaughan's maximal primitive basic mean, followed by
the imprimitive conductor grouping, gives the classical high-conductor
bound with six logarithms.

Reference: R. C. Vaughan, lecture notes on the Bombieri–Vinogradov theorem,
pp. 3–6 (https://personal.science.psu.edu/rcv4/Bombieri.pdf).
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Finset ArithmeticFunction DirichletCharacter

private theorem abel_reciprocal_tail_le (Q R : ℕ) (hQ : 1≤Q) (hR : 1≤R)
    (W : ℕ → ℝ) (hW : ∀ n, 0≤W n) (A B C : ℝ)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hprefix : ∀ t : ℕ, 1≤t → t≤Q →
      (∑ r ∈ range (t+1), W r) ≤ A+B*t+C*t^2) :
    ∑ r ∈ Ioc R Q, (r:ℝ)⁻¹ * W r ≤
      2*(A/R+B*(1+Real.log Q)+C*Q) := by
  let H := 1+Real.log Q
  have hH : 1≤H := by dsimp [H]; linarith [Real.log_natCast_nonneg Q]
  have hR0 : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  by_cases hRQ : R < Q
  · let G (t:ℕ) := ∑ i ∈ range (t+1), W i
    have hG (t:ℕ) : 0≤G t := sum_nonneg fun i _=>hW i
    let D (i:ℕ) := (i:ℝ)⁻¹-((i:ℝ)+1)⁻¹
    have hD (i:ℕ) (hi : 0 < i) : 0≤D i ∧ D i≤((i:ℝ)^2)⁻¹ := by
      have hi' : (0:ℝ) < i := by exact_mod_cast hi
      have h : D i=1/((i:ℝ)*(i+1)) := by dsimp [D]; field_simp; ring
      rw [h]
      refine ⟨by positivity,?_⟩
      rw [one_div]
      exact inv_anti₀ (by positivity) (by nlinarith)
    have habel :
        (∑ r ∈ Ioc R Q, (r:ℝ)⁻¹*W r) =
          (Q:ℝ)⁻¹*G Q - ((R:ℝ)+1)⁻¹*G R +
            ∑ i ∈ Ioc R (Q-1), D i*G i := by
      have h := sum_Ioc_by_parts (fun i:ℕ=>(i:ℝ)⁻¹) W hRQ
      simp only [smul_eq_mul,Nat.cast_add,Nat.cast_one] at h
      rw [h]
      change (Q:ℝ)⁻¹*G Q - ((R:ℝ)+1)⁻¹*G R -
        (∑ i ∈ Ioc R (Q-1), (((i:ℝ)+1)⁻¹-(i:ℝ)⁻¹)*G i) = _
      have heq : -(∑ i ∈ Ioc R (Q-1), (((i:ℝ)+1)⁻¹-(i:ℝ)⁻¹)*G i) =
          ∑ i ∈ Ioc R (Q-1), D i*G i := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i _=>?_
        dsimp [D]
        ring
      rw [← heq]
      ring
    have hend : (Q:ℝ)⁻¹*G Q ≤ A/R+B+C*Q := by
      calc
        _ ≤ (Q:ℝ)⁻¹*(A+B*Q+C*Q^2) :=
          mul_le_mul_of_nonneg_left (hprefix Q hQ le_rfl) (by positivity)
        _ = A/Q+B+C*Q := by field_simp
        _ ≤ _ := by
          have hrq : (R:ℝ)≤Q := by exact_mod_cast hRQ.le
          gcongr
    have htail : ∑ i ∈ Ioc R (Q-1), D i*G i ≤ A/R+B*H+C*Q := by
      have hterm (i:ℕ) (hi:i∈Ioc R (Q-1)) :
          D i*G i ≤ A*((i:ℝ)^2)⁻¹+B*(i:ℝ)⁻¹+C := by
        obtain ⟨hil,hiu⟩ := mem_Ioc.mp hi
        have hi0 : 0 < i := by omega
        have hi' : (0:ℝ) < i := by exact_mod_cast hi0
        calc
          _ ≤ D i*(A+B*i+C*i^2) :=
            mul_le_mul_of_nonneg_left (hprefix i (by omega) (by omega)) (hD i hi0).1
          _ ≤ ((i:ℝ)^2)⁻¹*(A+B*i+C*i^2) :=
            mul_le_mul_of_nonneg_right (hD i hi0).2 (by positivity)
          _ = _ := by field_simp
      have hR' : R≤Q-1 := by omega
      have hs2 : ∑ i ∈ Ioc R (Q-1), ((i:ℝ)^2)⁻¹ ≤ (R:ℝ)⁻¹ := by
        refine (sum_Ioc_inv_sq_le_sub (α:=ℝ) (by omega) hR').trans ?_
        linarith [show 0≤((Q-1:ℕ):ℝ)⁻¹ by positivity]
      have hs1 : ∑ i ∈ Ioc R (Q-1), (i:ℝ)⁻¹ ≤ H := by
        have hs : Ioc R (Q-1) ⊆ Icc 1 Q := by
          intro i hi
          have := mem_Ioc.mp hi
          exact mem_Icc.mpr ⟨by omega,by omega⟩
        exact (sum_le_sum_of_subset_of_nonneg hs fun _ _ _=>by positivity).trans
          (Sieve.sum_inv_le_log Q hQ)
      have hcard : (#(Ioc R (Q-1)):ℝ)≤Q := by rw [Nat.card_Ioc]; exact_mod_cast (by omega : Q-1-R≤Q)
      calc
        _ ≤ ∑ i ∈ Ioc R (Q-1), (A*((i:ℝ)^2)⁻¹+B*(i:ℝ)⁻¹+C) :=
          sum_le_sum hterm
        _ = A*(∑ i ∈ Ioc R (Q-1), ((i:ℝ)^2)⁻¹)+
            B*(∑ i ∈ Ioc R (Q-1), (i:ℝ)⁻¹)+C*#(Ioc R (Q-1)) := by
          rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,mul_comm C]
        _ ≤ _ := by
          rw [div_eq_mul_inv]
          gcongr
    rw [habel]
    have hneg : 0≤((R:ℝ)+1)⁻¹*G R := mul_nonneg (by positivity) (hG R)
    nlinarith [mul_nonneg hB (show 0≤H-1 by linarith)]
  · rw [Ioc_eq_empty hRQ,sum_empty]
    positivity

private theorem primitive_error_eq_norm {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (y : ℕ) :
    characterMangoldtError χ y = ‖∑ n ∈ Ioc 0 y, (Λ n:ℂ)*χ n‖ := by
  classical
  have hne : χ≠1 := by
    rw [ne_eq,eq_one_iff_conductor_eq_one,(isPrimitive_def _).mp hχ]
    omega
  simp [characterMangoldtError,hne,mul_comm]

open Classical in
/-- The primitive-character mean without the conductor weight above a threshold,
obtained by partial summation of Vaughan's basic mean-value theorem. -/
theorem primitive_high_conductor_mean_le (Q X R : ℕ) (hQ : 1≤Q) (hX : 2≤X) (hR : 1≤R)
    (Y : (r:ℕ) → DirichletCharacter ℂ r → ℕ) (hY : ∀ r ψ, Y r ψ≤X) :
    (∑ r ∈ Ioc 0 Q, (r.totient:ℝ)⁻¹ *
        ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive ∧ R < r,
          characterMangoldtError ψ (Y r ψ)) ≤
      2400*((X:ℝ)/R+(X:ℝ)^(5/6:ℝ)*(1+Real.log Q)+Q*Real.sqrt X)*
        (1+Real.log ((X:ℝ)*Q))^5 := by
  classical
  let L := 1+Real.log ((X:ℝ)*Q)
  have hL : 1≤L := by
    dsimp [L]
    linarith [Real.log_nonneg (show (1:ℝ)≤(X:ℝ)*Q by
      exact_mod_cast (show 1≤X*Q from Nat.mul_pos (by omega) (by omega)))]
  let W (r:ℕ) :=
    if 1 < r then (r/r.totient:ℝ) *
      ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive, characterMangoldtError ψ (Y r ψ) else 0
  have hW (r:ℕ) : 0≤W r := by
    dsimp [W]
    split_ifs
    · exact mul_nonneg (by positivity) (sum_nonneg fun _ _=>norm_nonneg _)
    · exact le_rfl
  have hprefix (t:ℕ) (ht:1≤t) (htQ:t≤Q) :
      (∑ r ∈ range (t+1), W r) ≤
        1200*L^5*(X:ℝ)+1200*L^5*(X:ℝ)^(5/6:ℝ)*t+
          (1200*L^5*Real.sqrt X)*t^2 := by
    have hs : range (t+1) = insert 0 (Icc 1 t) := by
      ext r
      simp only [mem_range,mem_insert,mem_Icc]
      omega
    rw [hs,sum_insert (by simp),show W 0=0 by simp [W],zero_add]
    have hv := vaughan_basic_mean_value t X ht hX Y hY
    calc
      _ ≤ ∑ r ∈ Icc 1 t, (r/r.totient:ℝ)*
          ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive, ‖∑ n ∈ Ioc 0 (Y r ψ), (Λ n:ℂ)*ψ n‖ := by
        refine sum_le_sum fun r hr=>?_
        by_cases h : 1 < r
        · simp only [W,h,ite_true]
          have : NeZero r := ⟨by omega⟩
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_le_sum fun ψ hψ=>
            (primitive_error_eq_norm h ψ (mem_filter.mp hψ).2 (Y r ψ)).le
        · simp only [W,h,ite_false]
          exact mul_nonneg (by positivity) (sum_nonneg fun _ _=>norm_nonneg _)
      _ ≤ _ := by
        refine hv.trans ?_
        have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
        have hp : (X:ℝ)*t ≤ (X:ℝ)*Q := by gcongr
        have hl := Real.log_le_log (by positivity : (0:ℝ) < (X:ℝ)*t) hp
        have hl0 : 0≤1+Real.log ((X:ℝ)*t) := by
          linarith [Real.log_nonneg (show (1:ℝ)≤(X:ℝ)*t by exact_mod_cast (show 1≤X*t from Nat.mul_pos (by omega) (by omega)))]
        calc
          _ ≤ 1200*(X+t*(X:ℝ)^(5/6:ℝ)+t^2*Real.sqrt X)*L^5 := by gcongr; linarith
          _ = _ := by ring
  have hA : 0≤1200*L^5*(X:ℝ) := by positivity
  have hB : 0≤1200*L^5*(X:ℝ)^(5/6:ℝ) := by positivity
  have hC : 0≤1200*L^5*Real.sqrt X := by positivity
  have hab := abel_reciprocal_tail_le Q R hQ hR W hW _ _ _ hA hB hC hprefix
  have heq :
      (∑ r ∈ Ioc 0 Q, (r.totient:ℝ)⁻¹ *
        ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive ∧ R < r,
          characterMangoldtError ψ (Y r ψ)) =
        ∑ r ∈ Ioc R Q, (r:ℝ)⁻¹*W r := by
    have hs : (Ioc 0 Q).filter (fun r=>R < r) = Ioc R Q := by
      ext r
      simp only [mem_filter,mem_Ioc]
      omega
    rw [← hs,sum_filter]
    refine sum_congr rfl fun r hr=>?_
    by_cases h : R < r
    · have h1 : 1 < r := hR.trans_lt h
      have h0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      simp only [h,and_true,ite_true,W,h1]
      field_simp
    · simp [h]
  rw [heq]
  refine hab.trans_eq ?_
  dsimp [L]
  ring

/-- The total cost of omitted prime powers under conductor reduction is
absorbed by the square-root term of the classical Bombieri mean. -/
theorem conductor_correction_le (Q X:ℕ) (hQ:1≤Q) (hX:2≤X) :
    (Q:ℝ)*(Nat.clog 2 X:ℝ)*Real.log Q ≤
      2*Q*Real.sqrt X*(1+Real.log ((X:ℝ)*Q))^6 := by
  let L := 1+Real.log ((X:ℝ)*Q)
  have hlo : L=1+Real.log X+Real.log Q := by
    dsimp [L]
    rw [Real.log_mul (by exact_mod_cast (show X≠0 by omega)) (by exact_mod_cast (show Q≠0 by omega))]
    ring
  have hL : 1≤L := by rw [hlo]; linarith [Real.log_natCast_nonneg X,Real.log_natCast_nonneg Q]
  have hk : (Nat.clog 2 X:ℝ)≤2*L := by
    have h := LargeSieve.clog_levels_le_log (M:=X) (by omega)
    rw [hlo]
    linarith [Real.log_natCast_nonneg Q]
  have hlogQ : Real.log Q≤L := by rw [hlo]; linarith [Real.log_natCast_nonneg X]
  have hs : (1:ℝ)≤Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (show 1≤X by omega)
  calc
    _ ≤ Q*(2*L)*L := by gcongr
    _ = 2*(Q:ℝ)*L^2 := by ring
    _ ≤ 2*Q*Real.sqrt X*L^6 := by
      have hp := pow_le_pow_right₀ hL (by decide : 2≤6)
      calc
        _ ≤ 2*(Q:ℝ)*L^6 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hs (show 0≤2*(Q:ℝ) by positivity)
          have h' := mul_le_mul_of_nonneg_right h (show 0≤L^6 by positivity)
          simpa only [mul_one] using h'

open Classical in
/-- Vaughan's intermediate high-conductor estimate (p. 5, equation (10)),
now summed over all actual characters including imprimitive ones. We allow
arbitrary character-dependent cutoffs; the factor log(2Q/R) in the middle
term can be bounded by one plus log Q. -/
theorem high_conductor_character_mean_le (Q X R : ℕ) (hQ : 1≤Q) (hX : 2≤X) (hR : 1≤R)
    (Y : (q:ℕ) → DirichletCharacter ℂ q → ℕ) (hY : ∀ q χ, Y q χ≤X) :
    (∑ q ∈ Ioc 0 Q, (q.totient:ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q with R < χ.conductor,
          ‖∑ n ∈ Ioc 0 (Y q χ), χ n * (Λ n:ℂ)‖) ≤
      10000*((X:ℝ)/R+(X:ℝ)^(5/6:ℝ)*(1+Real.log Q)+Q*Real.sqrt X)*
        (1+Real.log ((X:ℝ)*Q))^6 := by
  classical
  obtain ⟨T,hT,hmean⟩ := exists_character_mean_cutoffs Q X hQ
  have heq :
      (∑ q ∈ Ioc 0 Q, (q.totient:ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q with R < χ.conductor,
          ‖∑ n ∈ Ioc 0 (Y q χ), χ n * (Λ n:ℂ)‖) =
      ∑ q ∈ Ioc 0 Q, (q.totient:ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q with R < χ.conductor, characterMangoldtError χ (Y q χ) := by
    refine sum_congr rfl fun q hq=>?_
    have : NeZero q := ⟨(mem_Ioc.mp hq).1.ne'⟩
    congr 1
    refine sum_congr rfl fun χ hχ=>?_
    have hne : χ≠1 := by
      rw [ne_eq,eq_one_iff_conductor_eq_one]
      have := (mem_filter.mp hχ).2
      omega
    simp [characterMangoldtError,hne]
  rw [heq]
  have hm :
      (∑ q ∈ Ioc 0 Q, (q.totient:ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q with R < χ.conductor, characterMangoldtError χ (Y q χ)) ≤
      4*(1+Real.log Q)*(∑ r ∈ Ioc 0 Q, (r.totient:ℝ)⁻¹ *
        ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive ∧ R < r,
          characterMangoldtError ψ (T r ψ)) + Q*(Nat.clog 2 X:ℝ)*Real.log Q := by
    convert hmean (fun r=>R < r) Y hY using 1 <;> congr! 8
  refine hm.trans ?_
  let L := 1+Real.log ((X:ℝ)*Q)
  let H := 1+Real.log Q
  let S := (X:ℝ)/R+(X:ℝ)^(5/6:ℝ)*H+Q*Real.sqrt X
  have hH : 1≤H := by dsimp [H]; linarith [Real.log_natCast_nonneg Q]
  have hLH : H≤L := by
    dsimp [H,L]
    rw [Real.log_mul (by exact_mod_cast (show X≠0 by omega)) (by exact_mod_cast (show Q≠0 by omega))]
    linarith [Real.log_natCast_nonneg X]
  have hL : 1≤L := hH.trans hLH
  have hSX : (Q:ℝ)*Real.sqrt X≤S := by
    dsimp [S]
    linarith [show 0≤(X:ℝ)/R by positivity,show 0≤(X:ℝ)^(5/6:ℝ)*H by positivity]
  have hS : 0≤S := le_trans (by positivity) hSX
  have hcor : (Q:ℝ)*(Nat.clog 2 X:ℝ)*Real.log Q≤2*S*L^6 :=
    (conductor_correction_le Q X hQ hX).trans (by
      calc
        _ = 2*((Q:ℝ)*Real.sqrt X)*L^6 := by ring
        _ ≤ _ := by gcongr)
  calc
    _ ≤ 4*H*(2400*S*L^5)+2*S*L^6 := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (primitive_high_conductor_mean_le Q X R hQ hX hR T hT) (by positivity)) hcor
    _ ≤ 4*L*(2400*S*L^5)+2*S*L^6 := by gcongr
    _ ≤ _ := by
      change _ ≤ 10000*S*L^6
      nlinarith [mul_nonneg hS (pow_nonneg (show 0≤L by linarith) 6)]

end TruthMines.Core.NumberTheory.Analytic
