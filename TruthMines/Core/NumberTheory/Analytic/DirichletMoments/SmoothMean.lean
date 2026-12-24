module

public import TruthMines.Core.NumberTheory.Analytic.DirichletMoments.EnergyBounds
public import TruthMines.Core.NumberTheory.Analytic.DirichletMoments.UniformTruncation
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The smooth square series on a dyadic height shell

The short block is split into its unsmoothed term and the residue-subtracted
line at -1/8. The long blocks use the line at four. In the shell the
analytic length is between one fourth and one times the chosen cutoff.
Weighted finite Cauchy–Schwarz and geometric decay control all long
blocks simultaneously, uniformly in the finite cutoff. This is the core
analytic estimate behind the classical fourth moment.
-/

@[expose] public section

open Complex Finset MeasureTheory

namespace TruthMines.Core.NumberTheory.Analytic.DirichletMoments

open DirichletAFE

private theorem sum_Icc_dyadic (f : ℕ→ℂ) (N : ℕ) (hN : 0<N) (J : ℕ) :
    (∑ n∈Icc 1 (N*2^J),f n) =
      (∑ n∈Icc 1 N,f n)+∑ j∈range J,∑ n∈Ioc (N*2^j) (N*2^(j+1)),f n := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hle : N*2^J≤N*2^(J+1) := Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hdis : Disjoint (Icc 1 (N*2^J)) (Ioc (N*2^J) (N*2^(J+1))) := by
      refine disjoint_left.mpr fun n hn hm=>?_
      simp only [mem_Icc,mem_Ioc] at hn hm
      omega
    have he : Icc 1 (N*2^(J+1))=Icc 1 (N*2^J) ∪ Ioc (N*2^J) (N*2^(J+1)) := by
      ext n
      have hp : 0<N*2^J := by positivity
      simp only [mem_Icc,mem_union,mem_Ioc]
      omega
    rw [he,sum_union hdis,ih,sum_range_succ]
    ring

set_option maxHeartbeats 800000 in
open Classical in
/-- The complete infinite smooth L-square series on the height shell admits
a nonnegative integrable majorant of its squared modulus. Its mean over
the full enclosing interval and primitive-character family has the
Montgomery log-fourth scale. -/
theorem exists_smooth_square_mean_majorant (B : ℝ) (hB : 0<B) :
    ∃ C : ℝ, 0<C ∧ ∀ {q U : ℕ} [NeZero q] (hU : 0<U)
      (σ : ℝ) (hσ : 1/4≤σ) (hσ' : σ≤3/4)
      (hstrip : |σ-1/2|≤B/(1+Real.log ((2*q*U:ℕ):ℝ))),
      ∃ G : DirichletCharacter ℂ q → ℝ → ℝ,
        (∀ χ t,0≤G χ t) ∧
        (∀ χ,IntegrableOn (G χ) (Set.Icc (-(U:ℝ)) U)) ∧
        (∀ χ (t:ℝ),|t|≤U→(U:ℝ)/2≤1+|t|→
          ‖∑' n:ℕ,smoothTerm χ ((σ:ℂ)+(t:ℂ)*I) 2 n‖^2≤G χ t) ∧
        (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Set.Icc (-(U:ℝ)) U,G χ t)≤
          C*(q.totient:ℝ)*U*(1+Real.log ((2*q*U:ℕ):ℝ))^4 := by
  obtain ⟨Cn,hCn,hneg⟩ := exists_line_square_block_majorant (c:= -1/8) (by norm_num) (by norm_num)
  obtain ⟨Cp,hCp,hpos⟩ := exists_line_square_block_majorant (c:=4) (by norm_num) (by norm_num)
  let C0 : ℝ := 2*Real.exp (2*B)*(2+4*Real.pi)
  let C1 : ℝ := 32*Cn*Real.exp (2*B)*(2+4*Real.pi)
  let C2 : ℝ := 64*Cp*Real.exp (2*B)*(2+8*Real.pi)
  refine ⟨4*(C0+C1+4*C2+2),by unfold C0 C1 C2; positivity,?_⟩
  intro q U _ hU σ hσ hσ' hstrip
  let N : ℕ := 2*q*U
  let L : ℝ := 1+Real.log N
  let A : ℝ := (q.totient:ℝ)*U*L^4
  let E := Set.Icc (-(U:ℝ)) (U:ℝ)
  let S := Icc 1 N
  let Wn : ℝ := 4*(N:ℝ)^(-1/8:ℝ)
  let Wp : ℝ := (N:ℝ)^4
  have hN : 0<N := Nat.mul_pos (Nat.mul_pos (by norm_num) (NeZero.pos q)) hU
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hU0 : (0:ℝ)≤U := by positivity
  have hq0 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hL : 1≤L := by unfold L; linarith [Real.log_nonneg (by exact_mod_cast hN : (1:ℝ)≤N)]
  have hA : 0≤A := by unfold A; positivity
  have hS0 (n:ℕ) (hn:n∈S) : 0<n := (mem_Icc.mp hn).1
  obtain ⟨J,hJ⟩ := exists_uniform_smooth_truncation (q:=q) hU hσ hσ'
  obtain ⟨Gn,hGn0,hGni,hGnp,hGnm⟩ := hneg (q:=q) hN S (by rfl) σ hσ hσ' hU0 Wn
  let R (j:ℕ) : ℝ := (2:ℝ)^j
  let M (j:ℕ) : ℕ := N*2^(j+1)
  let T (j:ℕ) : Finset ℕ := Ioc (N*2^j) (M j)
  have hT (j:ℕ) : T j ⊆ Icc 1 (M j) := by intro n hn; simp only [T,mem_Ioc,mem_Icc] at *; omega
  have hT0 (j n:ℕ) (hn:n∈T j) : 0<n := (mem_Icc.mp (hT j hn)).1
  have hlong (j:ℕ) := hpos (q:=q) (M:=M j) (by unfold M; positivity) (T j) (hT j) σ hσ hσ' hU0 Wp
  choose Gp hGp0 hGpi hGpp hGpm using hlong
  let P (χ:DirichletCharacter ℂ q) (t:ℝ) := ‖squareBlock χ ((σ:ℂ)+(t:ℂ)*I) S‖^2
  let H (χ:DirichletCharacter ℂ q) (t:ℝ) := ∑ j∈range J,R j*Gp j χ t
  let G (χ:DirichletCharacter ℂ q) (t:ℝ) := 4*(P χ t+Gn χ t+2*H χ t+1)
  have hPi (χ:DirichletCharacter ℂ q) : IntegrableOn (P χ) E :=
    ((continuous_squareBlock χ σ S hS0).norm.pow 2).continuousOn.integrableOn_Icc
  have hHi (χ:DirichletCharacter ℂ q) : IntegrableOn (H χ) E :=
    integrable_finsetSum _ (fun j _=>(hGpi j χ).const_mul (R j))
  have h1i : IntegrableOn (fun _ : ℝ => (1:ℝ)) E := by unfold E; exact integrable_const 1
  have hGi (χ:DirichletCharacter ℂ q) : IntegrableOn (G χ) E :=
    (((hPi χ).add (hGni χ)).add ((hHi χ).const_mul 2)).add h1i |>.const_mul 4
  have hH0 (χ:DirichletCharacter ℂ q) (t:ℝ) : 0≤H χ t := by
    unfold H R
    exact sum_nonneg fun j _=>mul_nonneg (by positivity) (hGp0 j χ t)
  have hG0 (χ:DirichletCharacter ℂ q) (t:ℝ) : 0≤G χ t := by
    unfold G P
    linarith [sq_nonneg ‖squareBlock χ ((σ:ℂ)+(t:ℂ)*I) S‖,hGn0 χ t,hH0 χ t]
  have hR0 (j:ℕ) : 0<R j := by unfold R; positivity
  have hR1 (j:ℕ) : 1≤R j := by unfold R; exact one_le_pow₀ (by norm_num)
  have hRinv (j:ℕ) : (1/2:ℝ)^j*(R j)=1 := by unfold R; rw [← mul_pow]; norm_num
  have hWn (t:ℝ) (ht:(U:ℝ)/2≤1+|t|) :
      (analyticLength q ((σ:ℂ)+(t:ℂ)*I) 2)^(-1/8:ℝ)≤Wn := by
    rw [analyticLength_two]
    have hx : (0:ℝ)<q*(1+|t|) := by positivity
    have hlow : (N:ℝ)/4≤(q:ℝ)*(1+|t|) := by
      unfold N
      push_cast
      nlinarith [mul_nonneg hq0.le (show 0≤1+|t|-(U:ℝ)/2 by linarith)]
    rw [show (-1/8:ℝ)=-(1/8) by ring,Real.rpow_neg hx.le]
    calc
      _ ≤ (((N:ℝ)/4)^(1/8:ℝ))⁻¹ := inv_anti₀ (by positivity)
          (Real.rpow_le_rpow (by positivity) hlow (by norm_num))
      _ = (4:ℝ)^(1/8:ℝ)*(N:ℝ)^(-1/8:ℝ) := by
        rw [Real.div_rpow hN0.le (by norm_num),show (-1/8:ℝ)=-(1/8) by ring,Real.rpow_neg hN0.le,inv_div,div_eq_mul_inv]
      _ ≤ _ := by
        unfold Wn
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) (by norm_num : (1/8:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have hWp (t:ℝ) (ht:|t|≤U) :
      (analyticLength q ((σ:ℂ)+(t:ℂ)*I) 2)^(4:ℝ)≤Wp := by
    rw [analyticLength_two]
    unfold Wp
    norm_num only [Real.rpow_ofNat]
    apply pow_le_pow_left₀ (by positivity) _ 4
    have hU1 : (1:ℝ)≤U := by exact_mod_cast hU
    unfold N
    push_cast
    nlinarith [mul_nonneg hq0.le (show 0≤(U:ℝ)-|t| by linarith),
      mul_nonneg hq0.le (show 0≤(U:ℝ)-1 by linarith)]
  refine ⟨G,hG0,hGi,?_,?_⟩
  · intro χ t ht ht'
    let s : ℂ := (σ:ℂ)+(t:ℂ)*I
    let x : ℂ := squareBlock χ s S
    let y : ℂ := lineSquareBlock χ s (-1/8) S
    let z (j:ℕ) : ℂ := lineSquareBlock χ s 4 (T j)
    have hs : (1/4:ℝ)≤s.re := by simpa [s] using hσ
    have hs' : s.re≤3/4 := by simpa [s] using hσ'
    have hsplit : ∑ n∈Icc 1 (N*2^J),smoothTerm χ s 2 n =
        x+y+∑ j∈range J,z j := by
      rw [sum_Icc_dyadic _ N hN J,smoothBlock_eq_add_negative χ hs hs' S hS0]
      congr 1
      exact sum_congr rfl fun j _=>smoothBlock_eq_positive χ hs hs' (T j) (hT0 j) (by norm_num)
    have herr : ‖(∑' n:ℕ,smoothTerm χ s 2 n)-(x+y+∑ j∈range J,z j)‖≤1 := by
      rw [← hsplit]
      exact hJ χ t ht
    have hy : ‖y‖^2≤Gn χ t := hGnp χ t (hWn t ht')
    have hz (j:ℕ) : ‖z j‖^2≤Gp j χ t := hGpp j χ t (hWp t ht)
    have hzsum : ‖∑ j∈range J,z j‖^2≤2*H χ t := by
      have hcs : (∑ j∈range J,‖z j‖)^2≤
          (∑ j∈range J,(1/2:ℝ)^j)*H χ t := by
        unfold H
        refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _=>by positivity)
          (fun j _=>mul_nonneg (hR0 j).le (hGp0 j χ t)) (fun j _=>?_ )
        rw [← mul_assoc,hRinv,one_mul]
        exact hz j
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
        (hcs.trans (mul_le_mul_of_nonneg_right (sum_geometric_two_le J) (hH0 χ t)))
    let V : ℂ := ∑' n:ℕ,smoothTerm χ s 2 n
    have hv : ‖V‖≤‖x‖+‖y‖+‖∑ j∈range J,z j‖+1 := by
      have he : V=x+y+∑ j∈range J,z j+(V-(x+y+∑ j∈range J,z j)) := by ring
      calc
        ‖V‖ = ‖x+y+∑ j∈range J,z j+(V-(x+y+∑ j∈range J,z j))‖ := congrArg norm he
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) herr)
    change ‖V‖^2≤G χ t
    calc
      _ ≤ (‖x‖+‖y‖+‖∑ j∈range J,z j‖+1)^2 := pow_le_pow_left₀ (norm_nonneg _) hv _
      _ ≤ 4*(‖x‖^2+‖y‖^2+‖∑ j∈range J,z j‖^2+1) := by
        nlinarith [sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖-‖∑ j∈range J,z j‖),
          sq_nonneg (‖y‖-‖∑ j∈range J,z j‖),sq_nonneg (‖x‖-1),
          sq_nonneg (‖y‖-1),sq_nonneg (‖∑ j∈range J,z j‖-1)]
      _ ≤ G χ t := by unfold G P; change _≤4*(‖x‖^2+Gn χ t+2*H χ t+1); linarith
  · have hfactor : 2*(U:ℝ)+2*Real.pi*N/q=(U:ℝ)*(2+4*Real.pi) := by
      unfold N
      push_cast
      field_simp
      ring
    have hmain : (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,∫ t in E,P χ t)≤C0*A := by
      have he := squareBlockEnergy_short_le hN hB (c:=0) le_rfl hstrip
      rw [add_zero,mul_zero,Real.rpow_zero,mul_one] at he
      have hh := squareBlock_mean_square_le (q:=q) hN S (by rfl) σ hU0
      rw [hfactor] at hh
      calc
        _ ≤ (q.totient:ℝ)*(U:ℝ)*(2+4*Real.pi)*squareBlockEnergy σ S := hh.trans_eq (by ring)
        _ ≤ (q.totient:ℝ)*(U:ℝ)*(2+4*Real.pi)*(2*Real.exp (2*B)*L^4) :=
          mul_le_mul_of_nonneg_left he (by positivity)
        _ = _ := by unfold C0 A; ring
    have hWpow : Wn^2*(N:ℝ)^(-2*(-1/8:ℝ))=16 := by
      unfold Wn
      rw [mul_pow,← Real.rpow_mul_natCast hN0.le,mul_assoc,← Real.rpow_add hN0]
      norm_num
    have hshort : (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,∫ t in E,Gn χ t)≤C1*A := by
      rw [hfactor] at hGnm
      calc
        _ ≤ Cn*Wn^2*((q.totient:ℝ)*((U:ℝ)*(2+4*Real.pi))*squareBlockEnergy (σ+(-1/8)) S) := by
          exact hGnm
        _ ≤ Cn*Wn^2*((q.totient:ℝ)*((U:ℝ)*(2+4*Real.pi))*
              (2*Real.exp (2*B)*(N:ℝ)^(-2*(-1/8:ℝ))*L^4)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact squareBlockEnergy_short_le hN hB (c:= -1/8) (by norm_num) hstrip
        _ = Cn*((q.totient:ℝ)*(U:ℝ)*(2+4*Real.pi))*
              (2*Real.exp (2*B)*L^4)*(Wn^2*(N:ℝ)^(-2*(-1/8:ℝ))) := by ring
        _ = _ := by rw [hWpow]; unfold C1 A; ring
    have htail (j:ℕ) : (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,∫ t in E,Gp j χ t)≤C2*A/(R j)^2 := by
      have hfactor' : 2*(U:ℝ)+2*Real.pi*M j/q≤(U:ℝ)*(2+8*Real.pi)*R j := by
        have he : 2*(U:ℝ)+2*Real.pi*M j/q=(U:ℝ)*(2+8*Real.pi*R j) := by
          unfold M N R
          push_cast
          rw [pow_succ]
          field_simp
          ring
        rw [he]
        calc
          _ ≤ (U:ℝ)*((2+8*Real.pi)*R j) := mul_le_mul_of_nonneg_left (by nlinarith [hR1 j]) hU0
          _ = _ := by ring
      have hE : squareBlockEnergy (σ+4) (T j)≤64*Real.exp (2*B)*L^4/((N:ℝ)^8*(R j)^3) :=
        squareBlockEnergy_long_le hN hB hσ hstrip j
      have hEn : 0≤squareBlockEnergy (σ+4) (T j) :=
        sum_nonneg fun _ _=>sq_nonneg _
      have hφ : 0≤(q.totient:ℝ) := by exact_mod_cast Nat.zero_le q.totient
      have hfac0 : 0≤(q.totient:ℝ)*((U:ℝ)*(2+8*Real.pi)*R j) :=
        mul_nonneg hφ (mul_nonneg (mul_nonneg hU0 (by positivity : 0≤2+8*Real.pi)) (hR0 j).le)
      calc
        _ ≤ Cp*Wp^2*((q.totient:ℝ)*(2*(U:ℝ)+2*Real.pi*M j/q)*squareBlockEnergy (σ+4) (T j)) := hGpm j
        _ ≤ Cp*Wp^2*((q.totient:ℝ)*((U:ℝ)*(2+8*Real.pi)*R j)*
            (64*Real.exp (2*B)*L^4/((N:ℝ)^8*(R j)^3))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hfactor' hφ) hE hEn hfac0)
            (mul_nonneg hCp.le (sq_nonneg _))
        _ = _ := by unfold Wp C2 A; field_simp [(hR0 j).ne',hN0.ne']
    have hTailM :
        (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,∑ j∈range J,R j*(∫ t in E,Gp j χ t))≤2*C2*A := by
      rw [sum_comm]
      calc
        _ = ∑ j∈range J,R j*(∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,∫ t in E,Gp j χ t) := by
          exact sum_congr rfl fun j _=>by rw [mul_sum]
        _ ≤ ∑ j∈range J,R j*(C2*A/(R j)^2) := sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (htail j) (hR0 j).le
        _ = C2*A*∑ j∈range J,(1/2:ℝ)^j := by
          rw [mul_sum]
          refine sum_congr rfl fun j _=>?_
          have he : (1/2:ℝ)^j=(R j)⁻¹ := by
            unfold R; rw [div_pow,one_pow,one_div]
          rw [he]
          field_simp [(hR0 j).ne']
        _ ≤ _ := (mul_le_mul_of_nonneg_left (sum_geometric_two_le J) (by unfold C2; positivity)).trans_eq (by ring)
    have hcard : (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,(2*(U:ℝ)))≤2*(q.totient:ℝ)*U := by
      have hcount : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
        rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      calc
        _ ≤ ∑ χ : DirichletCharacter ℂ q,(2*(U:ℝ)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
        _ = _ := by rw [sum_const,card_univ,hcount,nsmul_eq_mul]; ring
    have hconst : (∫ _t in E,(1:ℝ))=2*(U:ℝ) := by
      unfold E
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -(U:ℝ)≤U),
        intervalIntegral.integral_const]
      simp
      ring
    have hIntegral (χ:DirichletCharacter ℂ q) : (∫ t in E,G χ t)=
        4*((∫ t in E,P χ t)+(∫ t in E,Gn χ t)+2*(∑ j∈range J,R j*(∫ t in E,Gp j χ t))+2*(U:ℝ)) := by
      have hiA : IntegrableOn (fun t=>P χ t+Gn χ t+2*H χ t) E :=
        ((hPi χ).add (hGni χ)).add ((hHi χ).const_mul 2)
      have hiB : IntegrableOn (fun t=>P χ t+Gn χ t) E := (hPi χ).add (hGni χ)
      have hiC : IntegrableOn (fun t=>2*H χ t) E := (hHi χ).const_mul 2
      unfold G
      rw [integral_const_mul,integral_add hiA h1i,integral_add hiB hiC,
        integral_add (hPi χ) (hGni χ),integral_const_mul,hconst]
      unfold H
      rw [integral_finsetSum _ (fun j _=>(hGpi j χ).const_mul (R j))]
      simp_rw [integral_const_mul]
      rfl
    change (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,∫ t in E,G χ t)≤_
    simp_rw [hIntegral]
    rw [← mul_sum]
    simp only [sum_add_distrib]
    rw [show (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,2*(∑ j∈range J,R j*(∫ t in E,Gp j χ t))) =
      2*(∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,∑ j∈range J,R j*(∫ t in E,Gp j χ t)) by rw [mul_sum]]
    have hcA : 2*(q.totient:ℝ)*U≤2*A := by
      unfold A
      have h := one_le_pow₀ hL (n:=4)
      nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0≤2*(q.totient:ℝ)*U)]
    have hresult := add_le_add (add_le_add (add_le_add hmain hshort)
      (mul_le_mul_of_nonneg_left hTailM (by norm_num : 0≤(2:ℝ)))) (hcard.trans hcA)
    have hb := mul_le_mul_of_nonneg_left hresult (by norm_num : 0≤(4:ℝ))
    refine hb.trans_eq ?_
    unfold A
    ring

end TruthMines.Core.NumberTheory.Analytic.DirichletMoments
