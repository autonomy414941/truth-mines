-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.WeightedChartJets4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticCoefficientFlatWeight4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticTraceAFE4

/-! # Smooth flat AFE chart integrands: a common compact support and
arbitrary-order uniform rapid decay in the arithmetic index -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Set Filter MeasureTheory Polynomial
open scoped Classical BigOperators Matrix Matrix.Norms.Operator Topology
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V3" => Fin 3→ℝ
local notation "U4" => Fin 3→Fin 4→ℝ

theorem rescaleQuarticCoeff4_contDiff (p k : ℕ) : ContDiff ℝ (⊤:ℕ∞) (rescaleQuarticCoeff4 p k) := by
  unfold rescaleQuarticCoeff4
  exact contDiff_pi.mpr fun i=>contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3=>ℝ) i)

theorem exists_chartRawCoeffBound4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (c : ℝ) (hc : c≠0) (hdet : |c|=1) :
    ∃ R : ℝ,0<R ∧ ∀ (N : ℕ) (j : Fin 13) (x : V3) (u : U4),
      (∃ i,R < |x i|)→weightedChartTest4 f N j (rescaleQuarticCoeff4 p k x) c hc u=0 := by
  obtain ⟨L,hL,hLtest⟩ := admissibleArchTest4_compact_detOne f hf
  have hcont : Continuous (matrixQuarticCoeff4 (R:=ℝ)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_charpolyCoeff4 3).neg
    · exact continuous_charpolyCoeff4 2
    · exact (continuous_charpolyCoeff4 1).neg
  let r (i : Fin 3) := (p:ℝ)^(-(((i.val+1)*k:ℕ):ℝ)/4)
  have hr (i : Fin 3) : 0<r i := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hR (i : Fin 3) : ∃ B : ℝ,0≤B ∧ ∀ A∈L,|matrixQuarticCoeff4 A i|≤B := by
    obtain ⟨B,hB⟩ := hL.bddAbove_image (((continuous_apply i).comp hcont).abs.continuousOn)
    exact ⟨max 0 B,le_max_left _ _,fun A hA=>(hB ⟨A,hA,rfl⟩).trans (le_max_right _ _)⟩
  choose B hB hBb using hR
  let R := 1+∑ i : Fin 3,B i/r i
  refine ⟨R,by unfold R; exact zero_lt_one.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>div_nonneg (hB i) (hr i).le)),fun N j x u hx=>?_⟩
  by_cases hd : (freeFrame4 u).det=0
  · simp [weightedChartTest4,hd]
  have hFz : f (orbitChart4 j (rescaleQuarticCoeff4 p k x) c hc u)=0 := by
    by_contra hn
    let G := orbitChart4 j (rescaleQuarticCoeff4 p k x) c hc u
    have hpoly : G.val.charpoly=steinbergCharPoly 4 (rescaleQuarticCoeff4 p k x) c := by
      unfold G
      rw [orbitChart4_as_conj,gl4_groupConj_charpoly,quarticCompanionGL4_val,quarticCompanion_charpoly4]
    have hcoeff : matrixQuarticCoeff4 G.val=rescaleQuarticCoeff4 p k x :=
      (steinbergCharPoly4_inj ((matrix_charpoly_eq_steinberg4 G.val).symm.trans hpoly)).1
    have hGL : G.val∈L := hLtest G (show |G.val.det|=1 from by rw [show G.val.det=c from orbitChart4_det j _ c hc u]; exact hdet) hn
    obtain ⟨i,hi⟩ := hx
    have hb := hBb i G.val hGL
    rw [hcoeff] at hb
    change |r i*x i|≤B i at hb
    rw [abs_mul,abs_of_pos (hr i)] at hb
    have hh : |x i|≤B i/r i := (le_div_iff₀ (hr i)).mpr (by rwa [mul_comm])
    have hle : B i/r i≤R := (Finset.single_le_sum (f:=fun i=>B i/r i) (fun j _=>div_nonneg (hB j) (hr j).le) (Finset.mem_univ i)).trans (by unfold R; linarith)
    exact (not_le_of_gt hi) (hh.trans hle)
  simp [weightedChartTest4,hFz]

def afeChart4 (f : RealGL4→ℂ) (p k N : ℕ) (c : ℝ) (hc : c≠0)
    (m α : ℝ) (j : Fin 13) (x : V3) (u : U4) : ℂ :=
  weightedChartTest4 f N j (rescaleQuarticCoeff4 p k x) c hc u *
    coefficientFlatAFEWeight4 (c*(p:ℝ)^k) m α x

theorem afeChart4_contDiff (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k N : ℕ) (hp : p.Prime) (hN : 2≤N) (c : ℝ) (hc : c≠0)
    (m α : ℝ) (hm : 1≤m) (hα : 0<α) (hα' : α<1) (j : Fin 13) (u : U4) :
    ContDiff ℝ (⊤:ℕ∞) (fun x : V3=>afeChart4 f p k N c hc m α j x u) := by
  have hc' : c*(p:ℝ)^k≠0 := mul_ne_zero hc (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  exact ((weightedChartTest4_contDiff f hf N hN j c hc u).comp (rescaleQuarticCoeff4_contDiff p k)).mul
    (coefficientFlatAFEWeight4_contDiff _ m α hc' hm hα hα')

theorem smoothedAFEKernel4_chartSum (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k N m : ℕ) (hp : p.Prime) (hN : 2≤N) (hm : 0<m) (ε : ℤ) (hε : |(ε:ℝ)|=1)
    (hc : (ε:ℝ)≠0) (α : ℝ) (x : V3) :
    smoothedAFEKernel4 f p k m ε α x=
      ∑ j : Fin 13,∫ u : U4,afeChart4 f p k N (ε:ℝ) hc m α j x u := by
  let c := (ε:ℝ)*(p:ℝ)^k
  by_cases hD : quarticDiscPoly x c=0
  · unfold smoothedAFEKernel4
    dsimp only
    rw [show quarticDiscPoly x ((ε:ℝ)*(p:ℝ)^k)=0 from hD,abs_zero,if_pos rfl]
    have hZ : coefficientFlatAFEWeight4 c m α x=0 := by
      unfold coefficientFlatAFEWeight4 signedFlatAFEWeight4 positiveFlatAFEWeight4
      simp [hD,flatLogJet4]
    simp [afeChart4,hZ,c]
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hD' : quarticDiscPoly (rescaleQuarticCoeff4 p k x) (ε:ℝ)≠0 := by
    rw [rescaleQuarticCoeff4_eq_dilation p k hp,←quarticRootDilation4_det p k hp (ε:ℝ),quarticDiscPoly_dilate4]
    exact mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _).ne') hD
  unfold smoothedAFEKernel4
  dsimp only
  rw [if_neg (abs_ne_zero.mpr hD)]
  rw [archNormalizedOrbital4_partition f hf N hN _ _ hc hε hD',Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold afeChart4 coefficientFlatAFEWeight4
  rw [integral_mul_const,signedFlatAFEWeight4_eq _ _ _ _ hmR hD,←quarticRealSignature_rescale4 p k hp ε]
  rfl

/-- Arbitrarily high powers of the raw discriminant absorb the entire
inverse-discriminant jet growth, after the fixed weighted dilation. -/
theorem exists_afeChart4_uniformJets (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (c : ℝ) (hc : c≠0) (hdet : |c|=1)
    (α : ℝ) (hα : 0<α) (hα' : α<1) (n L : ℕ) :
    ∃ K : Set U4,IsCompact K ∧ ∃ R : ℝ,0<R ∧ ∃ C : ℝ,0<C ∧
      (∀ m : ℝ,1≤m→∀ j x u,u∉K→afeChart4 f p k (n+2) c hc m α j x u=0) ∧
      (∀ m : ℝ,1≤m→∀ j x u,(∃ i,R < |x i|)→afeChart4 f p k (n+2) c hc m α j x u=0) ∧
      ∀ m : ℝ,1≤m→∀ i≤ n,∀ j x u,‖iteratedFDeriv ℝ i (fun y : V3=>afeChart4 f p k (n+2) c hc m α j y u) x‖≤C*m^(-(L:ℝ)) := by
  let N := n+2
  let P := N*(n+1)
  let c' := c*(p:ℝ)^k
  have hc' : c'≠0 := mul_ne_zero hc (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  let S := rescaleQuarticCoeff4 p k
  have hS : ContDiff ℝ (⊤:ℕ∞) S := rescaleQuarticCoeff4_contDiff p k
  let r := (p:ℝ)^(-(k:ℝ)/4)
  have hr : 0<r := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hscale (x : V3) : quarticDiscPoly (S x) c=r^12*quarticDiscPoly x c' := by
    change quarticDiscPoly (rescaleQuarticCoeff4 p k x) c=_
    rw [rescaleQuarticCoeff4_eq_dilation p k hp,←quarticRootDilation4_det p k hp c,quarticDiscPoly_dilate4]
  obtain ⟨K,hK,B,hB,hzero,hBb⟩ := exists_weightedChartTest4_jetBound f hf c hc hdet n N le_rfl
  obtain ⟨R,hR,hRz⟩ := exists_chartRawCoeffBound4 f hf p k hp c hc hdet
  let X := Icc (fun _ : Fin 3=>-R) (fun _ : Fin 3=>R)
  have hX : IsCompact X := isCompact_Icc
  obtain ⟨A,hA,hAb⟩ := exists_compactJetBound4 S Set.univ X isOpen_univ hX (subset_univ _) hS.contDiffOn n
  obtain ⟨C,hC,hCb⟩ := coefficientFlatAFEWeight4_jetBound c' α hc' hα hα' X hX n L P
  obtain ⟨D₀,hD₀⟩ := hX.bddAbove_image (quarticDiscPoly_contDiff4 c').continuous.abs.continuousOn
  let E := (max 1 D₀)^P*(max 1 (r^12)⁻¹)^P
  let C₀ := (2:ℝ)^n*(n.factorial:ℝ)*B*A^n*C*E
  have hE : 0<E := by unfold E; positivity
  have hC₀ : 0<C₀ := by unfold C₀; positivity
  refine ⟨K,hK,R,hR,C₀,hC₀,fun m _ j x u hu=>?_,fun m _ j x u hx=>?_,?_⟩
  · unfold afeChart4
    rw [hzero j (rescaleQuarticCoeff4 p k x) u hu,zero_mul]
  · unfold afeChart4
    rw [hRz N j x u hx,zero_mul]
  intro m hm i hi j x u
  let V := fun y=>weightedChartTest4 f N j (S y) c hc u
  let W := coefficientFlatAFEWeight4 c' m α
  have hV : ContDiff ℝ (⊤:ℕ∞) V := (weightedChartTest4_contDiff f hf N (by dsimp [N]; omega) j c hc u).comp hS
  have hW : ContDiff ℝ (⊤:ℕ∞) W := coefficientFlatAFEWeight4_contDiff c' m α hc' hm hα hα'
  by_cases hx : x∈X
  · have hprod := norm_iteratedFDeriv_mul_le hV hW (n:=i) x (by exact_mod_cast (le_top : (i:ℕ∞)≤⊤))
    change ‖iteratedFDeriv ℝ i (V*W) x‖≤_
    apply hprod.trans
    change (∑ l∈Finset.range (i+1),(i.choose l:ℝ)*‖iteratedFDeriv ℝ l V x‖*‖iteratedFDeriv ℝ (i-l) W x‖)≤C₀*m^(-(L:ℝ))
    by_cases hD : quarticDiscPoly x c'=0
    · calc
        (∑ l∈Finset.range (i+1),(i.choose l:ℝ)*‖iteratedFDeriv ℝ l V x‖*‖iteratedFDeriv ℝ (i-l) W x‖) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hji : j≤ i := by have := Finset.mem_range.mp hj; omega
          have hh := hCb m hm (i-j) (by omega) x hx
          have hP : (P:ℝ)≠0 := by exact_mod_cast (show P≠0 by unfold P N; positivity)
          rw [hD,abs_zero,Real.zero_rpow hP,mul_zero] at hh
          rw [show ‖iteratedFDeriv ℝ (i-j) W x‖=0 from le_antisymm hh (norm_nonneg _),mul_zero]
        _ ≤ _ := by positivity
    · let d := |quarticDiscPoly x c'|
      have hd : 0<d := abs_pos.mpr hD
      have hDn : quarticDiscPoly (S x) c≠0 := by rw [hscale]; exact mul_ne_zero (pow_ne_zero _ hr.ne') hD
      have hnorm : |quarticDiscPoly (S x) c|=r^12*d := by rw [hscale,abs_mul,abs_of_pos (pow_pos hr _)]
      let M := (max 1 |quarticDiscPoly (S x) c|⁻¹)^P
      have hMd : M*d^P≤E := by
        unfold M E
        rw [hnorm,←mul_pow]
        have hdR : d≤max 1 D₀ := (hD₀ ⟨x,hx,rfl⟩).trans (le_max_right _ _)
        have hh : (max 1 (r^12*d)⁻¹)*d≤max 1 D₀*max 1 (r^12)⁻¹ := by
          rw [max_mul_of_nonneg _ _ hd.le,one_mul,mul_inv, mul_assoc,inv_mul_cancel₀ hd.ne',mul_one]
          apply max_le
          · exact hdR.trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
          · exact (le_max_right 1 ((r^12)⁻¹)).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
        rw [←mul_pow]
        exact pow_le_pow_left₀ (by positivity) hh P
      have hVb (l : ℕ) (hl : l≤ i) : ‖iteratedFDeriv ℝ l V x‖≤(n.factorial:ℝ)*B*M*A^n := by
        have h₁ (j' : ℕ) (hj' : j'≤l) :
            ‖iteratedFDeriv ℝ j' (fun b=>weightedChartTest4 f N j b c hc u) (S x)‖≤B*M :=
          hBb j' (hj'.trans (hl.trans hi)) j (S x) u hDn
        have h₂ (j' : ℕ) (hj' : 1≤ j') (hjl : j'≤l) : ‖iteratedFDeriv ℝ j' S x‖≤A^j' :=
          (hAb j' (hjl.trans (hl.trans hi)) x hx).trans (by simpa only [pow_one] using (pow_le_pow_right₀ hA hj' : A^1≤A^j'))
        have hh := norm_iteratedFDeriv_comp_le (weightedChartTest4_contDiff f hf N (by dsimp [N]; omega) j c hc u) hS
          (by exact_mod_cast (le_top : (l:ℕ∞)≤⊤)) x h₁ h₂
        apply hh.trans
        calc
          _ ≤ (n.factorial:ℝ)*(B*M)*A^n := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le (hl.trans hi)) (by positivity)
            · exact pow_le_pow_right₀ hA (hl.trans hi)
            · positivity
            · positivity
          _ = _ := by ring
      calc
        _ ≤ ∑ j'∈Finset.range (i+1),(i.choose j':ℝ)*((n.factorial:ℝ)*B*A^n*C*E*m^(-(L:ℝ))) := by
          apply Finset.sum_le_sum
          intro j' hj'
          have hji : j'≤ i := by have := Finset.mem_range.mp hj'; omega
          have hWb := hCb m hm (i-j') (by omega) x hx
          rw [Real.rpow_natCast] at hWb
          calc
            _ ≤ (i.choose j':ℝ)*((n.factorial:ℝ)*B*M*A^n)*(C*m^(-(L:ℝ))*d^P) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hVb j' hji) (by positivity)) hWb (norm_nonneg _) (by positivity)
            _ = (i.choose j':ℝ)*((n.factorial:ℝ)*B*A^n*C*m^(-(L:ℝ)))*(M*d^P) := by ring
            _ ≤ _ := by
              apply (mul_le_mul_of_nonneg_left hMd (by positivity)).trans
              ring_nf
              exact le_rfl
        _ = (2:ℝ)^i*((n.factorial:ℝ)*B*A^n*C*E*m^(-(L:ℝ))) := by
          rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
        _ ≤ _ := by
          apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi) (by positivity)).trans
          unfold C₀
          ring_nf
          exact le_rfl
  · have hO : IsOpen Xᶜ := hX.isClosed.isOpen_compl
    have hEq : (V*W) =ᶠ[𝓝 x] (fun _=>0) := by
      filter_upwards [hO.mem_nhds hx] with y hy
      have hh : ∃ i,R < |y i| := by
        by_contra! hn
        exact hy ⟨fun i=>(abs_le.mp (hn i)).1,fun i=>(abs_le.mp (hn i)).2⟩
      change V y*W y=0
      rw [show V y=0 from hRz N j y u hh,zero_mul]
    have hh := (hEq.iteratedFDeriv ℝ i).eq_of_nhds
    change ‖iteratedFDeriv ℝ i (V*W) x‖≤_
    rw [hh]
    cases i with
    | zero => simp; positivity
    | succ t => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity

end TruthMines.Results.GL4BeyondEndoscopy
