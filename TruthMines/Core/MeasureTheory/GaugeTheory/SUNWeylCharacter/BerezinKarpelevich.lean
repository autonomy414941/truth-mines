/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.SchurRankStability
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.ChargedSchurSeries
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.HarishChandraHermitian
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Berezin–Karpelevich integral: full rectangular character expansion

The actual two independent compact unitary groups U(N+d) and U(N)
carry normalized Haar measures. The four external complex rectangular
matrices are arbitrary; no invertibility, positivity, or eigenvalue
separation is assumed. The Schur series is Theorem 2.3 in Novak,
*Combinatorics of the Berezin–Karpelevich integral* (2025).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open BigOperators Matrix Finset _root_.MeasureTheory Classical Set
open scoped Matrix
open SUNWeylIntegration CompactHarmonic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
variable {N : ℕ} [NeZero N]

local instance (d : ℕ) : NeZero (N+d) := ⟨(Nat.add_pos_left (NeZero.pos N) d).ne'⟩

/-- The true rectangular double-unitary integral, at arbitrary complex coupling. -/
def berezinKarpelevich (d : ℕ) (τ : ℂ)
    (A B C D : Matrix (Fin (N+d)) (Fin N) ℂ) : ℂ :=
  ∫ U : UN (N+d), ∫ V : UN N,
    Complex.exp (τ*(Aᴴ*U.val*B*V.valᴴ+V.val*Dᴴ*U.valᴴ*C).trace)
      ∂unHaar N ∂unHaar (N+d)

/-- The exact double-unitary Schur coefficient, at any rank defect. -/
def berezinKarpelevichTerm (d : ℕ) (τ : ℂ)
    (X Y : Matrix (Fin N) (Fin N) ℂ) (s : SchurPartition N) : ℂ :=
  (τ^2)^(∑ i,s.val i) *
    ((∏ i : Fin N,(i.val.factorial:ℂ)) * (∏ i : Fin N,((d+i.val).factorial:ℂ))) *
      matrixSchur s X * matrixSchur s Y /
    ((∏ i : Fin N,((schurExponent s i).factorial:ℂ)) *
      (∏ i : Fin N,((schurExponent s i+d).factorial:ℂ)))

private def emptyPartition (N : ℕ) : SchurPartition N :=
  ⟨0,fun _ _ _ => le_rfl⟩

private theorem matrixSchur_empty (X : Matrix (Fin N) (Fin N) ℂ) :
    matrixSchur (emptyPartition N) X=1 := by
  have h := schurPolynomial_bialternant (emptyPartition N)
  change polynomialAlternant (0:Fin N → ℕ) =
    polynomialAlternant 0 * schurPolynomial (emptyPartition N) at h
  have hs : schurPolynomial (emptyPartition N)=1 :=
    mul_left_cancel₀ polynomialAlternant_zero_ne_zero (by simpa using h.symm)
  obtain ⟨x,hx⟩ := exists_charpoly_diagonal X
  rw [matrixSchur_eq_eval_of_charpoly (NeZero.pos N) _ hx,hs,map_one]

omit [NeZero N] in
private theorem partition_degree_zero (s : SchurPartition N) :
    (∑ i,s.val i)=0 ↔ s=emptyPartition N := by
  constructor
  · intro h
    apply Subtype.ext
    funext i
    have hi : s.val i≤∑ j,s.val j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change s.val i=0
    omega
  · rintro rfl
    simp [emptyPartition]

private theorem berezinKarpelevichTerm_zero (d : ℕ) (X Y : Matrix (Fin N) (Fin N) ℂ)
    (s : SchurPartition N) :
    berezinKarpelevichTerm d 0 X Y s = if s=emptyPartition N then 1 else 0 := by
  split_ifs with h
  · subst s
    have hE (i : Fin N) : schurExponent (emptyPartition N) i=i.val := by
      simp [schurExponent,emptyPartition]
    have hD : (∏ i : Fin N,(i.val.factorial:ℂ)) *
        (∏ i : Fin N,((i.val+d).factorial:ℂ)) ≠ 0 := by
      apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intro i _ <;>
        exact_mod_cast Nat.factorial_ne_zero _
    have hdegree : (∑ i,(emptyPartition N).val i)=0 := by simp [emptyPartition]
    simp only [berezinKarpelevichTerm,hdegree,pow_zero,one_mul,
      matrixSchur_empty,mul_one,hE,Nat.add_comm d]
    rw [div_self hD]
  · have hpos : 0<∑ i,s.val i := Nat.pos_of_ne_zero (mt (partition_degree_zero s).mp h)
    simp [berezinKarpelevichTerm,zero_pow hpos.ne']

set_option maxHeartbeats 1200000 in
open scoped Matrix.Norms.L2Operator in
/-- The absolutely convergent, full rectangular Berezin–Karpelevich Schur expansion.
Both compact Haar integrals and every term refer to native matrix products. -/
theorem hasSum_berezinKarpelevich (d : ℕ) (τ : ℂ)
    (A B C D : Matrix (Fin (N+d)) (Fin N) ℂ) :
    HasSum (berezinKarpelevichTerm d τ (Aᴴ*C) (Dᴴ*B)) (berezinKarpelevich d τ A B C D) ∧
      Summable (fun s => ‖berezinKarpelevichTerm d τ (Aᴴ*C) (Dᴴ*B) s‖) := by
  classical
  by_cases ht : τ=0
  · subst τ
    have hfun : berezinKarpelevichTerm d 0 (Aᴴ*C) (Dᴴ*B) =
        (fun s => if s=emptyPartition N then 1 else 0) := funext (berezinKarpelevichTerm_zero d _ _)
    rw [hfun]
    have h := hasSum_ite_eq (emptyPartition N) (1:ℂ)
    constructor
    · simpa [berezinKarpelevich] using h
    · simpa only [apply_ite, norm_one, norm_zero] using
        (hasSum_ite_eq (emptyPartition N) (1:ℝ)).summable
  let hN := NeZero.pos N
  let hM := Nat.add_pos_left hN d
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let X (U : UN (N+d)) := Dᴴ*U.valᴴ*C
  let Y (U : UN (N+d)) := Aᴴ*U.val*B
  let P (U : UN (N+d)) := X U*Y U
  let dim (s : SchurPartition N) := (irrepOfIndex hN (partitionIndex hN s)).dimension
  let w (s : SchurPartition N) := schurTaylorWeight s
  let F (s : SchurPartition N) (U : UN (N+d)) :=
    ((τ^2)^(∑ i,s.val i)*w s*matrixSchur s (P U))*(w s/(dim s:ℂ))
  have hd (s : SchurPartition N) : 1≤dim s := Nat.succ_le_succ (Nat.zero_le _)
  have hX : Continuous X := (continuous_const.matrix_mul continuous_subtype_val.matrix_conjTranspose).matrix_mul continuous_const
  have hY : Continuous Y := (continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const
  have hP : Continuous P := hX.mul hY
  obtain ⟨r,hr⟩ := (isCompact_univ (X:=UN (N+d))).bddAbove_image hP.norm.continuousOn
  let R := max r 0
  have hR (U : UN (N+d)) : ‖P U‖≤R :=
    (hr (Set.mem_image_of_mem _ (Set.mem_univ U))).trans (le_max_left _ _)
  obtain ⟨K,hK,hb⟩ := matrixSchur_taylor_bound hN (τ^2)
    (show 0≤R from le_max_right _ _) (show R<R+1 by linarith)
  have hw : Summable (fun s : SchurPartition N => ‖w s‖) := by
    simpa [w] using summable_schurTaylor_majorant (N:=N) 1 (by norm_num)
  let W := ∑' s : SchurPartition N, ‖w s‖
  have hW (s : SchurPartition N) : ‖w s‖≤W := hw.le_tsum s (fun _ _ => norm_nonneg _)
  have hW0 : 0≤W := tsum_nonneg (fun _ => norm_nonneg _)
  let G (s : SchurPartition N) := (K*(‖w s‖*(‖τ^2‖*(R+1))^(∑ i,s.val i)))*W
  have hG : Summable G :=
    ((summable_schurTaylor_majorant _ (by positivity)).mul_left K).mul_right W
  have hGn (s : SchurPartition N) : 0≤G s := by dsimp [G]; positivity
  have hFD (s : SchurPartition N) : ‖w s/(dim s:ℂ)‖≤W := by
    rw [norm_div,Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) (by exact_mod_cast hd s)).trans (hW s)
  have hF (s : SchurPartition N) (U : UN (N+d)) : ‖F s U‖≤G s := by
    dsimp only [F]
    rw [norm_mul]
    apply mul_le_mul (hb s _ (hR U)) (hFD s) (norm_nonneg _)
    positivity
  have hi (s : SchurPartition N) : Integrable (F s) (unHaar (N+d)) :=
    (((continuous_const.mul ((continuous_matrixSchur s).comp hP)).mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hn : Summable (fun s => ∫ U,‖F s U‖ ∂unHaar (N+d)) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_ hG
    intro s
    simpa using integral_mono (hi s).norm (integrable_const (G s)) (hF s)
  have hsum := hasSum_integral_of_summable_integral_norm hi hn
  have hshift (s : SchurPartition N) : shiftedPartition s 0=s := by
    apply Subtype.ext
    funext i
    simp [shiftedPartition]
  have hinner (U : UN (N+d)) : (∑' s, F s U) =
      ∫ V : UN N, Complex.exp (τ*(Aᴴ*U.val*B*V.valᴴ+V.val*Dᴴ*U.valᴴ*C).trace) ∂unHaar N := by
    have h := (hasSum_charged_matrix 0 τ ht (X U) (Y U)).1
    have he (s : SchurPartition N) : chargedSchurTermMatrix 0 τ (X U) (Y U) s=F s U := by
      simp only [chargedSchurTermMatrix,hshift,pow_zero,one_mul,F,w,P,dim]
      ring
    rw [funext he] at h
    have htrace (V : UN N) :
        (X U*V.val).trace+(Y U*V.valᴴ).trace =
          (Aᴴ*U.val*B*V.valᴴ+V.val*Dᴴ*U.valᴴ*C).trace := by
      rw [Matrix.trace_add,add_comm,Matrix.trace_mul_comm (X U) V.val]
      simp [X,Y,Matrix.mul_assoc]
    simpa only [pow_zero,one_mul,htrace] using h.tsum_eq
  simp_rw [hinner] at hsum
  have hrect (s : SchurPartition N) (U : UN (N+d)) :
      matrixSchur s (P U) =
        matrixSchur (padPartition s d) ((C*Aᴴ)*U.val*(B*Dᴴ)*U.valᴴ) := by
    let E : Matrix (Fin (N+d)) (Fin N) ℂ := C*Aᴴ*U.val*B
    let J : Matrix (Fin N) (Fin (N+d)) ℂ := Dᴴ*U.valᴴ
    calc
      _ = matrixSchur s (J*E) := by simp [P,X,Y,J,E,Matrix.mul_assoc]
      _ = matrixSchur (padPartition s d) (E*J) :=
        (matrixSchur_pad_rectangular hN s d E J).symm
      _ = _ := by simp [E,J,Matrix.mul_assoc]
  have hI (s : SchurPartition N) :
      (∫ U, F s U ∂unHaar (N+d)) = berezinKarpelevichTerm d τ (Aᴴ*C) (Dᴴ*B) s := by
    have he (U : UN (N+d)) :
        F s U = ((τ^2)^(∑ i,s.val i)*w s*(w s/(dim s:ℂ))) *
          matrixSchur (padPartition s d) ((C*Aᴴ)*U.val*(B*Dᴴ)*U.valᴴ) := by
      unfold F
      rw [hrect]
      ring
    simp_rw [he]
    rw [integral_const_mul,matrixSchur_orbit_UN,
      matrixSchur_pad_rectangular hN s d C Aᴴ,
      matrixSchur_pad_rectangular hN s d B Dᴴ]
    have hn : (dim s:ℂ)≠0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (hd s))
    have hm : ((irrepOfIndex hM (partitionIndex hM (padPartition s d))).dimension:ℂ)≠0 := by
      exact_mod_cast Nat.succ_ne_zero ((irrepOfIndex hM (partitionIndex hM (padPartition s d))).representative.dimensionMinusOne)
    have hweight := normalized_rectangular_weight d s
    change w s*w s/((dim s:ℂ)*((irrepOfIndex hM (partitionIndex hM (padPartition s d))).dimension:ℂ))=_ at hweight
    calc
      _ = (τ^2)^(∑ i,s.val i) *
          (w s*w s/((dim s:ℂ)*((irrepOfIndex hM (partitionIndex hM (padPartition s d))).dimension:ℂ))) *
          matrixSchur s (Aᴴ*C) * matrixSchur s (Dᴴ*B) := by
        field_simp [hn,hm]
      _ = _ := by rw [hweight,berezinKarpelevichTerm]; ring
  refine ⟨?_,?_⟩
  · simp_rw [hI] at hsum
    exact hsum
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hn
    intro s
    rw [← hI]
    exact norm_integral_le_integral_norm _

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
