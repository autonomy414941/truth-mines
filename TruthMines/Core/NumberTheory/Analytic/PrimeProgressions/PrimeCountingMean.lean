module

public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.ClassicalBombieriVinogradov
public import TruthMines.Core.NumberTheory.Arith.Prime.PrimeCounting
import Mathlib.Algebra.BigOperators.Module

/-!
# Bombieri mean for the ordinary prime count

The classical von Mangoldt mean transfers to the ordinary prime-count
discrepancy, centered at the global prime count divided by the totient.
We use the existing Core prime-count and Chebyshev residue-class functions,
the global proper-prime-power bound and discrete Abel summation.

Reference: R. C. Vaughan, lecture notes on the Bombieri–Vinogradov theorem,
p. 1 (https://personal.science.psu.edu/rcv4/Bombieri.pdf).
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Finset ArithmeticFunction TruthMines.Core.NumberTheory.Arith.Prime

private noncomputable def residueCoeff {q:ℕ} (a:ZMod q) (n:ℕ) : ℝ :=
  (if (n:ZMod q)=a then 1 else 0)-(q.totient:ℝ)⁻¹

private noncomputable def thetaSummand {q:ℕ} (a:ZMod q) (n:ℕ) : ℝ :=
  if n.Prime then Real.log n*residueCoeff a n else 0

private noncomputable def thetaCentered {q:ℕ} (a:ZMod q) (y:ℕ) : ℝ :=
  thetaResidueClass a y-Chebyshev.theta y/q.totient

private theorem primesLE_eq_filter_Ioc (y:ℕ) :
    y.primesLE=(Ioc 0 y).filter Nat.Prime := by
  rw [Nat.primesLE_eq_filter_Icc_zero]
  ext n
  simp only [mem_filter,mem_Icc,mem_Ioc,true_and,Nat.zero_le]
  constructor
  · intro h
    exact ⟨⟨h.2.pos,h.1⟩,h.2⟩
  · intro h
    exact ⟨h.1.2,h.2⟩

private theorem abs_residueCoeff_le {q:ℕ} (hq:0 < q) (a:ZMod q) (n:ℕ) :
    |residueCoeff a n|≤1 := by
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφ1 : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have h1 : (q.totient:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hφ1
  have h0 : 0 ≤ (q.totient:ℝ)⁻¹ := by positivity
  unfold residueCoeff
  split_ifs <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem thetaCentered_eq_sum {q:ℕ} (a:ZMod q) (y:ℕ) :
    thetaCentered a y=∑ n∈Ioc 0 y, thetaSummand a n := by
  rw [thetaCentered,thetaResidueClass,Chebyshev.theta_eq_sum_primesLE_log,
    Nat.floor_natCast,div_eq_mul_inv,sum_mul,← sum_sub_distrib,primesLE_eq_filter_Ioc,sum_filter]
  refine sum_congr rfl fun n _=>?_
  by_cases hp : n.Prime
  · simp only [hp,ite_true,thetaSummand,residueCoeff]
    split_ifs <;> ring
  · simp [hp,thetaSummand]

private theorem primeCountingResidueClass_centered_eq_sum {q:ℕ} (a:ZMod q) (y:ℕ) :
    (primeCountingResidueClass a y:ℝ)-y.primeCounting/q.totient =
      ∑ n∈Ioc 0 y, if n.Prime then residueCoeff a n else 0 := by
  have hc :
      (primeCountingResidueClass a y:ℝ)=
        ∑ n∈y.primesLE, if (n:ZMod q)=a then (1:ℝ) else 0 := by
    rw [primeCountingResidueClass,card_filter,Nat.cast_sum]
    simp
  have hg : (y.primeCounting:ℝ)/q.totient =
      ∑ _n∈y.primesLE, (q.totient:ℝ)⁻¹ := by
    rw [← Nat.primesLE_card_eq_primeCounting,sum_const,nsmul_eq_mul,div_eq_mul_inv]
  rw [hc,hg,← sum_sub_distrib,primesLE_eq_filter_Ioc,sum_filter]
  rfl

private theorem centeredTheta_le {q:ℕ} (hq:0 < q) (a:ZMod q) (y:ℕ) :
    |thetaCentered a y|≤
      |∑ n∈Ioc 0 y, vonMangoldt.residueClass a n-(y:ℝ)/q.totient|+
      (q.totient:ℝ)⁻¹*|Chebyshev.psi y-y|+
      (Chebyshev.psi y-Chebyshev.theta y) := by
  let S := ∑ n∈Ioc 0 y, Λ n*residueCoeff a n
  let P := ∑ n∈Ioc 0 y, vonMangoldt.residueClass a n
  have hS : S=P-Chebyshev.psi y/q.totient := by
    unfold S P
    rw [Chebyshev.psi,Nat.floor_natCast,div_eq_mul_inv,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun n _=>?_
    unfold residueCoeff
    by_cases h : (n:ZMod q)=a
    · simp [h,vonMangoldt.residueClass]
      ring
    · simp [h,vonMangoldt.residueClass]
  have hgap : S-thetaCentered a y =
      ∑ n∈Ioc 0 y with ¬n.Prime, Λ n*residueCoeff a n := by
    rw [thetaCentered_eq_sum,show S=∑ n∈Ioc 0 y, Λ n*residueCoeff a n from rfl,
      ← sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun n _=>?_
    by_cases hp : n.Prime
    · simp [hp,thetaSummand,vonMangoldt_apply_prime hp]
    · simp [hp,thetaSummand]
  have hdiff : |S-thetaCentered a y|≤Chebyshev.psi y-Chebyshev.theta y := by
    rw [hgap,Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,← Real.norm_eq_abs]
    refine norm_sum_le_of_le _ fun n _=>?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (abs_residueCoeff_le hq a n)
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hS' : |S|≤|P-(y:ℝ)/q.totient|+(q.totient:ℝ)⁻¹*|Chebyshev.psi y-y| := by
    rw [hS,show P-Chebyshev.psi y/q.totient =
      (P-(y:ℝ)/q.totient)+((y:ℝ)-Chebyshev.psi y)/q.totient by ring]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_div,abs_of_pos hφ,abs_sub_comm (y:ℝ)]
    congr 1
    rw [div_eq_mul_inv,mul_comm]
  calc
    _ = |S-(S-thetaCentered a y)| := by congr 1; ring
    _ ≤ |S|+|S-thetaCentered a y| := abs_sub _ _
    _ ≤ _ := add_le_add hS' hdiff

private theorem prime_count_abs_le_theta_max {q:ℕ} (a:ZMod q) {y X:ℕ} (hy:y ≤ X)
    {M:ℝ} (hM:0 ≤ M) (hmax:∀ t ≤ X, |thetaCentered a t|≤M) :
    |(primeCountingResidueClass a y:ℝ)-y.primeCounting/q.totient|≤2*M := by
  by_cases h2 : 2 ≤ y
  · let W (n:ℕ) := (Real.log n)⁻¹
    let b := thetaSummand a
    have hb0 : b 0=0 := by simp [b,thetaSummand]
    have hb1 : b 1=0 := by simp [b,thetaSummand]
    have hW (n:ℕ) (hn:2 ≤ n) : 0 ≤ W n := by
      exact inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
    have hWdec (n:ℕ) (hn:2 ≤ n) : W (n+1) ≤ W n := by
      apply inv_anti₀
      · exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      · exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast Nat.le_succ n)
    have hG (t:ℕ) : (∑ n∈range (t+1), b n)=thetaCentered a t := by
      have hs : range (t+1)=insert 0 (Ioc 0 t) := by
        ext n; simp only [mem_range,mem_insert,mem_Ioc]; omega
      rw [hs,sum_insert (by simp),hb0,zero_add,thetaCentered_eq_sum]
    have hG1 : ∑ n∈range (1+1), b n=0 := by simp [sum_range_succ,hb0,hb1]
    have hπ :
        (primeCountingResidueClass a y:ℝ)-y.primeCounting/q.totient =
          ∑ n∈Ioc 1 y, W n*b n := by
      rw [primeCountingResidueClass_centered_eq_sum]
      have hs : Ioc 1 y ⊆ Ioc 0 y := by
        intro n hn
        have h := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨by omega,h.2⟩
      rw [← sum_subset hs (fun n hn hn' => by
        have h : n=1 := by
          have := mem_Ioc.mp hn
          by_contra h
          exact hn' (mem_Ioc.mpr ⟨by omega,this.2⟩)
        have hn1 : ¬ Nat.Prime 1 := by decide
        simp [h,hn1])]
      refine sum_congr rfl fun n hn=>?_
      by_cases hp : n.Prime
      · have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hp.one_lt)
        simp only [b,thetaSummand,hp,ite_true,W]
        rw [← mul_assoc,inv_mul_cancel₀ hl.ne',one_mul]
      · simp [hp,b,thetaSummand]
    let D (i:ℕ) := W i-W (i+1)
    have hD (i:ℕ) (hi : 2 ≤ i) : 0 ≤ D i := sub_nonneg.mpr (hWdec i hi)
    have habel :
        (∑ n∈Ioc 1 y, W n*b n) =
          W y*thetaCentered a y+∑ i∈Ioc 1 (y-1), D i*thetaCentered a i := by
      have h := sum_Ioc_by_parts W b (show 1 < y by omega)
      rw [hG1] at h
      simp only [smul_eq_mul,hG,mul_zero,sub_zero] at h
      rw [h,sub_eq_add_neg,← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun i _=>?_
      dsimp [D]
      ring
    have htel : ∑ i∈Ioc 1 (y-1), D i=W 2-W y := by
      have hs : Ioc 1 (y-1)=Ico 2 y := by
        ext i; simp only [mem_Ioc,mem_Ico]; omega
      rw [hs]
      have ht := sum_Ico_sub W h2
      calc
        _ = -(∑ i∈Ico 2 y, (W (i+1)-W i)) := by
          rw [← sum_neg_distrib]
          exact sum_congr rfl fun i _=>by dsimp [D]; ring
        _ = _ := by rw [ht]; ring
    have hW2 : W 2 ≤ 2 := by
      have hlog := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
      norm_num at hlog
      dsimp [W]
      exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
    rw [hπ,habel]
    calc
      _ ≤ |W y*thetaCentered a y|+|∑ i∈Ioc 1 (y-1), D i*thetaCentered a i| := abs_add_le _ _
      _ ≤ W y*M+∑ i∈Ioc 1 (y-1), D i*M := by
        apply add_le_add
        · rw [abs_mul,abs_of_nonneg (hW y h2)]
          exact mul_le_mul_of_nonneg_left (hmax y hy) (hW y h2)
        · rw [← Real.norm_eq_abs]
          refine norm_sum_le_of_le _ fun i hi=>?_
          have hil := mem_Ioc.mp hi
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hD i (by omega))]
          exact mul_le_mul_of_nonneg_left (hmax i (by omega)) (hD i (by omega))
      _ = W 2*M := by rw [← sum_mul,htel]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hW2 hM
  · have hempty : y.primesLE=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hn1,hn2⟩ := Nat.mem_primesLE.mp hn
      exact h2 (hn2.two_le.trans hn1)
    rw [primeCountingResidueClass,← Nat.primesLE_card_eq_primeCounting,hempty]
    simp
    positivity

private theorem global_psi_error (A:ℝ) (hA:0 ≤ A) :
    ∃ C:ℝ, 0 < C ∧ ∀ x t:ℝ, 2 ≤ x → 0 ≤ t → t ≤ x →
      |Chebyshev.psi t-t|≤C*(x/(Real.log x)^A+Real.sqrt x*(1+Real.log x)^6) := by
  obtain ⟨C,hC,h⟩ := classical_bombieri_vinogradov A hA
  refine ⟨C,hC,?_⟩
  intro x t hx ht htx
  have h' := h 1 x (fun _=>t) (fun q=>(1:(ZMod q)ˣ)) le_rfl hx (fun _=>⟨ht,htx⟩)
  have heq : Ioc 0 ⌊(1:ℝ)⌋₊ = ({1}:Finset ℕ) := by norm_num
  rw [heq,sum_singleton] at h'
  have hψ : (∑ n∈Ioc 0 ⌊t⌋₊, vonMangoldt.residueClass ((1:(ZMod 1)ˣ):ZMod 1) n) =
      Chebyshev.psi t := by
    rw [Chebyshev.psi]
    refine sum_congr rfl fun n _=>?_
    have hn : (n:ZMod 1)=((1:(ZMod 1)ˣ):ZMod 1) := Subsingleton.elim _ _
    simp [vonMangoldt.residueClass,hn]
  simpa only [hψ,Nat.totient_one,Nat.cast_one,div_one,mul_one,one_mul] using h'

private theorem global_factor_absorb (A Q x:ℝ) (hA:0 ≤ A) (hQ:1 ≤ Q) (hx:2 ≤ x) :
    (1+Real.log Q)*(x/(Real.log x)^(A+1)+Real.sqrt x*(1+Real.log x)^6) ≤
      3*x/(Real.log x)^A+(2^(A+1)+1)*Q*Real.sqrt x*(1+Real.log (x*Q))^6 := by
  let U := Real.log x
  let H := 1+Real.log Q
  let L := 1+Real.log (x*Q)
  let J := (2:ℝ)^(A+1)
  let B := Q*Real.sqrt x*L^6
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 < Q := by linarith
  have hU0 : 0 < U := Real.log_pos (by linarith)
  have hU2 : (1/2:ℝ) ≤ U := by
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at h2
    exact h2.trans (Real.log_le_log two_pos hx)
  have hH : 1 ≤ H := by dsimp [H]; linarith [Real.log_nonneg hQ]
  have hLdef : L=1+U+Real.log Q := by dsimp [L,U]; rw [Real.log_mul hx0.ne' hQ0.ne']; ring
  have hL : 1 ≤ L := by rw [hLdef]; linarith [Real.log_nonneg hQ]
  have hHL : H ≤ L := by rw [hLdef]; dsimp [H]; linarith
  have hUL : 1+U ≤ L := by rw [hLdef]; linarith [Real.log_nonneg hQ]
  have hHQ : H ≤ Q := by dsimp [H]; linarith [Real.log_le_sub_one_of_pos hQ0]
  have hJ : 0 < J := by positivity
  have hB : 0 ≤ B := by positivity
  have h1 : H*(x/U^(A+1)) ≤ 3*x/U^A+J*B := by
    by_cases hQx : Q ≤ x
    · have hHU : H ≤ 3*U := by dsimp [H,U] at *; linarith [Real.log_le_log hQ0 hQx]
      calc
        _ ≤ (3*U)*(x/U^(A+1)) := by gcongr
        _ = 3*x/U^A := by rw [Real.rpow_add hU0,Real.rpow_one]; field_simp
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have hXQ : x ≤ Q*Real.sqrt x := by
        have hs : (1:ℝ) ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
        exact (le_of_lt (lt_of_not_ge hQx)).trans (by nlinarith [mul_nonneg hQ0.le (show 0 ≤ Real.sqrt x-1 by linarith)])
      have hJU : (U^(A+1))⁻¹ ≤ J := by
        apply (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hU0 _)).mpr
        dsimp [J]
        rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hU0.le]
        exact Real.one_le_rpow (by linarith) (by linarith)
      have hLp : L ≤ L^6 := by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 6)
      calc
        _ = H*x*(U^(A+1))⁻¹ := by rw [div_eq_mul_inv]; ring
        _ ≤ L*(Q*Real.sqrt x)*J := by gcongr
        _ ≤ L^6*(Q*Real.sqrt x)*J := by gcongr
        _ = J*B := by dsimp [B]; ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have h2 : H*(Real.sqrt x*(1+U)^6) ≤ B := by
    calc
      _ = H*Real.sqrt x*(1+U)^6 := by ring
      _ ≤ _ := by dsimp [B]; gcongr
  calc
    _ = H*(x/U^(A+1))+H*(Real.sqrt x*(1+U)^6) := by ring
    _ ≤ (3*x/U^A+J*B)+B := add_le_add h1 h2
    _ = _ := by dsimp [J,B,L,U]; ring

/-- **Classical Bombieri–Vinogradov for ordinary prime counting in residue
classes** (Vaughan, p. 1), with the global prime-count main term and the full
maximal additive error. All cutoffs are real and chosen independently in
each unit residue class. The proof is independent of the critical-line
theorem and uses the existing Core prime counts. -/
theorem classical_bombieri_vinogradov_prime_count (A:ℝ) (hA:0 ≤ A) :
    ∃ C:ℝ, 0 < C ∧ ∀ (Q x:ℝ) (y:ℕ→ℝ) (a:(q:ℕ)→(ZMod q)ˣ),
      1 ≤ Q → 2 ≤ x → (∀ q,0 ≤ y q ∧ y q ≤ x) →
      (∑ q∈Ioc 0 ⌊Q⌋₊,
        |(primeCountingResidueClass (a q:ZMod q) ⌊y q⌋₊:ℝ) -
          (Nat.primeCounting ⌊y q⌋₊:ℝ)/q.totient|) ≤
      C*(x/(Real.log x)^A+Q*Real.sqrt x*(1+Real.log (x*Q))^6) := by
  obtain ⟨C0,hC0,hbv⟩ := classical_bombieri_vinogradov A hA
  obtain ⟨C1,hC1,hg⟩ := global_psi_error (A+1) (by linarith)
  obtain ⟨Cp,hpow⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := max Cp 1
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  let J := (2:ℝ)^(A+1)
  have hJ : 0 < J := by positivity
  refine ⟨2*(C0+4*C1*(4+J)+D),by positivity,?_⟩
  intro Q x y a hQ hx hy
  let X := ⌊x⌋₊
  let Qn := ⌊Q⌋₊
  let U := Real.log x
  let H := 1+Real.log Q
  let L := 1+Real.log (x*Q)
  let P := x/U^A
  let B := Q*Real.sqrt x*L^6
  let G := C1*(x/U^(A+1)+Real.sqrt x*(1+U)^6)
  have hX' : (X:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hQn' : (Qn:ℝ) ≤ Q := Nat.floor_le (by linarith)
  have hQn : 1 ≤ Qn := (Nat.le_floor_iff (by linarith : 0 ≤ Q)).mpr (by simpa)
  have hX : 2 ≤ X := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr (by simpa)
  have hU0 : 0 < U := Real.log_pos (by linarith)
  have hH : 0 ≤ H := by dsimp [H]; linarith [Real.log_nonneg hQ]
  have hP : 0 ≤ P := by positivity
  have hB : 0 ≤ B := by positivity
  have hG : 0 ≤ G := by positivity
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg (show 1 ≤ x*Q by nlinarith)]
  have hmax (q:ℕ) := exists_max_image (range (X+1))
    (fun t=>|thetaCentered (a q:ZMod q) t|) ⟨0,mem_range.mpr (by omega)⟩
  let T (q:ℕ) := Classical.choose (hmax q)
  let M (q:ℕ) := |thetaCentered (a q:ZMod q) (T q)|
  have hT (q:ℕ) : T q ≤ X := by
    have h := mem_range.mp (Classical.choose_spec (hmax q)).1
    change Classical.choose (hmax q) ≤ X
    omega
  have hM (q:ℕ) : 0 ≤ M q := abs_nonneg _
  have hmax' (q t:ℕ) (ht:t ≤ X) : |thetaCentered (a q:ZMod q) t|≤M q :=
    (Classical.choose_spec (hmax q)).2 t (mem_range.mpr (by omega))
  have hTm (q:ℕ) : (T q:ℝ) ≤ x := (by exact_mod_cast hT q : (T q:ℝ) ≤ X).trans hX'
  have hglob (q:ℕ) : |Chebyshev.psi (T q)-T q|≤G :=
    hg x (T q) hx (by positivity) (hTm q)
  have hpowers (q:ℕ) : Chebyshev.psi (T q)-Chebyshev.theta (T q) ≤ D*Real.sqrt x := by
    calc
      _ ≤ Cp*Real.sqrt (T q) := hpow _
      _ ≤ D*Real.sqrt (T q) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ _ := by gcongr; exact hTm q
  have hterm (q:ℕ) (hq:0 < q) :
      M q≤|∑ n∈Ioc 0 (T q), vonMangoldt.residueClass (a q:ZMod q) n-
        (T q:ℝ)/q.totient|+(q.totient:ℝ)⁻¹*G+D*Real.sqrt x := by
    refine (centeredTheta_le hq (a q:ZMod q) (T q)).trans ?_
    exact add_le_add (add_le_add_right
      (mul_le_mul_of_nonneg_left (hglob q) (by positivity)) _) (hpowers q)
  have hsum := hbv Q x (fun q=>(T q:ℝ)) a hQ hx (fun q=>⟨by positivity,hTm q⟩)
  simp only [Nat.floor_natCast] at hsum
  have hinvφ : ∑ q∈Ioc 0 Qn, (q.totient:ℝ)⁻¹ ≤ 4*H := by
    refine (sum_inv_totient_le Qn hQn).trans ?_
    have hlog := Real.log_le_log (by exact_mod_cast (show 0 < Qn by omega)) hQn'
    dsimp [H]
    linarith
  have hG' : 4*H*G ≤ 4*C1*(3*P+(J+1)*B) := by
    dsimp [G,P,B]
    calc
      _ = 4*C1*(H*(x/U^(A+1)+Real.sqrt x*(1+U)^6)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [H,U,J,L]
        convert global_factor_absorb A Q x hA hQ hx using 1; ring
  have hD' : (Qn:ℝ)*(D*Real.sqrt x) ≤ D*B := by
    calc
      _ ≤ Q*(D*Real.sqrt x) := by gcongr
      _ = D*(Q*Real.sqrt x)*1 := by ring
      _ ≤ D*(Q*Real.sqrt x)*L^6 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL) (by positivity)
      _ = _ := by dsimp [B]; ring
  have hsumM : ∑ q∈Ioc 0 Qn,M q ≤ C0*(P+B)+4*C1*(3*P+(J+1)*B)+D*B := by
    calc
      _ ≤ ∑ q∈Ioc 0 Qn, (|∑ n∈Ioc 0 (T q), vonMangoldt.residueClass (a q:ZMod q) n-
        (T q:ℝ)/q.totient|+(q.totient:ℝ)⁻¹*G+D*Real.sqrt x) :=
        sum_le_sum fun q hq=>hterm q (mem_Ioc.mp hq).1
      _ ≤ C0*(P+B)+4*H*G+Qn*(D*Real.sqrt x) := by
        rw [sum_add_distrib,sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
        exact add_le_add_left (add_le_add hsum (mul_le_mul_of_nonneg_right hinvφ hG)) _
      _ ≤ _ := by gcongr
  calc
    _ ≤ ∑ q∈Ioc 0 Qn,2*M q := by
      refine sum_le_sum fun q _=>prime_count_abs_le_theta_max (a q:ZMod q)
        (Nat.floor_mono (hy q).2) (hM q) (hmax' q)
    _ ≤ 2*(C0*(P+B)+4*C1*(3*P+(J+1)*B)+D*B) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsumM (by norm_num)
    _ ≤ _ := by
      change _ ≤ 2*(C0+4*C1*(4+J)+D)*(P+B)
      have h1 : 3*P+(J+1)*B ≤ (4+J)*(P+B) := by
        calc
          _ ≤ (4+J)*P+(4+J)*B :=
            add_le_add (mul_le_mul_of_nonneg_right (by linarith) hP)
              (mul_le_mul_of_nonneg_right (by linarith) hB)
          _ = _ := by ring
      calc
        _ ≤ 2*(C0*(P+B)+4*C1*((4+J)*(P+B))+D*(P+B)) := by
          exact mul_le_mul_of_nonneg_left (add_le_add
            (add_le_add_right (mul_le_mul_of_nonneg_left h1 (by positivity)) _)
            (mul_le_mul_of_nonneg_left (by linarith) hD.le)) (by positivity)
        _ = _ := by ring

end TruthMines.Core.NumberTheory.Analytic
