-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CyclicAffineChartJets4

/-! # Uniform coefficient jets of the actual cyclic chart integrands -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Set Filter MeasureTheory
open scoped Classical BigOperators Matrix Matrix.Norms.Operator Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V3" => Fin 3→ℝ
local notation "U4" => Fin 3→Fin 4→ℝ

theorem cyclicWeightDen4_chart_pos (N : ℕ) (j : Fin 13) (b : V3) (c : ℝ) (hc : c≠0)
    (u : U4) (hu : (freeFrame4 u).det≠0) :
    0<cyclicWeightDen4 N (orbitChart4 j b c hc u).val := by
  apply lt_of_lt_of_le (b:=(cyclicDet4 j (orbitChart4 j b c hc u).val)^(2*N))
  · rw [cyclicDet4,orbitChart4_cyclicDet j b c hc u hu,show 2*N=2*N from rfl,pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hu) _
  · exact Finset.single_le_sum (f:=fun k : Fin 13=>(cyclicDet4 k (orbitChart4 j b c hc u).val)^(2*N))
      (fun k _=>by rw [pow_mul]; positivity) (Finset.mem_univ j)

theorem weightedChartTest4_eq_quotient (f : RealGL4→ℂ) (F : M4→ℂ)
    (hFF : ∀ A : RealGL4,f A=F A.val) (N : ℕ) (hN : 2≤N)
    (j : Fin 13) (b : V3) (c : ℝ) (hc : c≠0) (u : U4) (hu : (freeFrame4 u).det≠0) :
    weightedChartTest4 f N j b c hc u=
      |(freeFrame4 u).det|^(2*N-3) •
      ((cyclicWeightDen4 N (orbitChart4 j b c hc u).val)⁻¹ • F (orbitChart4 j b c hc u).val) := by
  let d := |(freeFrame4 u).det|
  have hd : 0<d := abs_pos.mpr hu
  have hpow : (freeFrame4 u).det^(2*N)=d^(2*N) := by
    unfold d
    rw [←abs_pow,abs_of_nonneg (by rw [pow_mul]; positivity)]
  have he : d⁻¹^3*d^(2*N)=d^(2*N-3) := by
    have hh : 2*N=3+(2*N-3) := by omega
    calc
      _ = d⁻¹^3*(d^3*d^(2*N-3)) := by rw [←pow_add,←hh]
      _ = _ := by rw [inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hd.ne'),one_mul]
  unfold weightedChartTest4 cyclicWeight4
  rw [cyclicDet4,orbitChart4_cyclicDet j b c hc u hu,hFF,hpow]
  change d⁻¹^3 • ((d^(2*N)/cyclicWeightDen4 N (orbitChart4 j b c hc u).val : ℝ) • F (orbitChart4 j b c hc u).val)=_
  rw [smul_smul,div_eq_mul_inv,←mul_assoc,he,smul_smul]

private theorem chartQuotient_contDiff4 (F : M4→ℂ) (hF : ContDiffOn ℝ (⊤:ℕ∞) F {A|A.det≠0})
    (N : ℕ) (j : Fin 13) (c : ℝ) (hc : c≠0) (u : U4) (hu : (freeFrame4 u).det≠0) :
    ContDiff ℝ (⊤:ℕ∞) (fun b : V3=>(cyclicWeightDen4 N (orbitChart4 j b c hc u).val)⁻¹ • F (orbitChart4 j b c hc u).val) := by
  let A := fun b : V3=>(orbitChart4 j b c hc u).val
  have hA : ContDiff ℝ (⊤:ℕ∞) A := orbitChart4_val_contDiff j c hc u hu
  have hS := (cyclicWeightDen4_contDiff N ⊤).comp hA
  have hF' : ContDiff ℝ (⊤:ℕ∞) (F ∘ A) := by
    rw [←contDiffOn_univ]
    exact hF.comp hA.contDiffOn fun b _=>by change (A b).det≠0; rw [show (A b).det=c from orbitChart4_det j b c hc u]; exact hc
  exact (hS.inv fun b=>(cyclicWeightDen4_chart_pos N j b c hc u hu).ne').smul hF'

theorem weightedChartTest4_contDiff (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (N : ℕ) (hN : 2≤N) (j : Fin 13) (c : ℝ) (hc : c≠0) (u : U4) :
    ContDiff ℝ (⊤:ℕ∞) (fun b : V3=>weightedChartTest4 f N j b c hc u) := by
  by_cases hu : (freeFrame4 u).det=0
  · have h : (fun b : V3=>weightedChartTest4 f N j b c hc u)=0 := by
      funext b
      simp [weightedChartTest4,hu]
    rw [h]
    exact contDiff_const
  obtain ⟨F,hF,hFF⟩ := hf.smooth_ext
  simp_rw [weightedChartTest4_eq_quotient f F hFF N hN j _ c hc u hu]
  exact (chartQuotient_contDiff4 F hF N j c hc u hu).const_smul _

private theorem pow_cancel_max_inv4 (q R : ℝ) (hq : 0<q) (hR : 1≤R) (hqr : q≤R)
    (a b : ℕ) (hab : b≤a) : q^a*(max 1 q⁻¹)^b≤R^a := by
  by_cases hq1 : q≤1
  · rw [max_eq_right (one_le_inv₀ hq |>.mpr hq1)]
    have h : a=b+(a-b) := by omega
    calc
      _ = q^(a-b) := by
        rw [show q^a=q^b*q^(a-b) from by rw [←pow_add,←h],inv_pow]
        field_simp
      _ ≤ 1 := pow_le_one₀ hq.le hq1
      _ ≤ _ := one_le_pow₀ hR
  · rw [max_eq_left (inv_le_one₀ hq |>.mpr (le_of_not_ge hq1)),one_pow,mul_one]
    exact pow_le_pow_left₀ hq.le hqr _

private theorem denominator_inverse_bound4 (δ D S : ℝ) (hδ : 0<δ) (hD : 0<D)
    (N : ℕ) (hS : δ^(2*N)*D^N≤S) :
    max 1 |S|⁻¹≤max 1 (δ^(2*N))⁻¹*(max 1 D⁻¹)^N := by
  have hs : 0<S := (mul_pos (pow_pos hδ _) (pow_pos hD _)).trans_le hS
  rw [abs_of_pos hs]
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (le_max_left _ _))
  · apply (inv_le_inv₀ hs (mul_pos (pow_pos hδ _) (pow_pos hD _))).mpr hS |>.trans
    rw [mul_inv,←inv_pow D N]
    exact mul_le_mul (le_max_right 1 (δ^(2*N))⁻¹) (pow_le_pow_left₀ (inv_nonneg.mpr hD.le) (le_max_right 1 D⁻¹) N) (by positivity) (by positivity)

/-- Uniform coefficient jets for all charts on a fixed compact frame set.
The power at a singular frame absorbs all inverse frame determinants,
leaving just a polynomial inverse-discriminant bound. -/
theorem exists_weightedChartTest4_jetBound (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (c : ℝ) (hc : c≠0) (hdet : |c|=1) (n N : ℕ) (hN : n+2≤N) :
    ∃ K : Set U4,IsCompact K ∧ ∃ C : ℝ,0<C ∧
      (∀ j : Fin 13,∀ b : V3,∀ u∉K,weightedChartTest4 f N j b c hc u=0) ∧
      ∀ (i : ℕ),i≤n→∀ (j : Fin 13) (b : V3) (u : U4),quarticDiscPoly b c≠0→
      ‖iteratedFDeriv ℝ i (fun x : V3=>weightedChartTest4 f N j x c hc u) b‖≤
        C*(max 1 |quarticDiscPoly b c|⁻¹)^(N*(n+1)) := by
  have hN' : 2≤N := by omega
  obtain ⟨L,hL,hLdet,K,hK,hSupp⟩ := exists_orbitChart4_compactSupport f hf c hc hdet
  obtain ⟨F,hF,hFF⟩ := hf.smooth_ext
  let U : Set M4 := {A|A.det≠0}
  have hU : IsOpen U := isOpen_ne_fun continuous_id.matrix_det continuous_const
  have hLU : L⊆U := fun A hA=>by change A.det≠0; rw [show A.det=c from hLdet hA]; exact hc
  let S := cyclicWeightDen4 N
  let G := fun A : M4=>(S A)⁻¹ • F A
  have hS : ContDiff ℝ (⊤:ℕ∞) S := cyclicWeightDen4_contDiff N ⊤
  let Ω := U∩{A|S A≠0}
  have hΩ : IsOpen Ω := hU.inter (isOpen_ne_fun hS.continuous continuous_const)
  have hG : ContDiffOn ℝ (⊤:ℕ∞) G Ω :=
    (hS.contDiffOn.inv fun A hA=>hA.2).smul (hF.mono inter_subset_left)
  obtain ⟨B,hB,hBb⟩ := exists_inverseSmoothJetBound4 S F U L hU hL hLU hS hF n
  obtain ⟨A,hA,hAb⟩ := orbitChart4_val_jetBound K hK
  obtain ⟨R,hR⟩ := hK.bddAbove_image continuous_freeFrame4.matrix_det.abs.continuousOn
  obtain ⟨δ,hδ,hδb⟩ := exists_cyclicWeightDen4_lower
  let J := max 1 (δ^(2*N))⁻¹
  let C := (max 1 R)^(2*N-3)*(n.factorial:ℝ)*B*J^(n+1)*A^n
  have hC : 0<C := by unfold C J; positivity
  refine ⟨K,hK,C,hC,?_,?_⟩
  · intro j b u hu
    by_cases hd : (freeFrame4 u).det=0
    · simp [weightedChartTest4,hd]
    have hfz : f (orbitChart4 j b c hc u)=0 := by
      by_contra hn
      exact hu (hSupp j b u hd hn).2
    simp [weightedChartTest4,hfz]
  intro i hi j b u hD
  let q := |(freeFrame4 u).det|
  let D := |quarticDiscPoly b c|
  let P := fun x : V3=>(orbitChart4 j x c hc u).val
  let W := fun x : V3=>weightedChartTest4 f N j x c hc u
  have hzero (hz : W =ᶠ[𝓝 b] (fun _=>0)) : iteratedFDeriv ℝ i W b=0 := by
    have hh := (hz.iteratedFDeriv ℝ i).eq_of_nhds
    cases i with
    | zero => simpa using hh
    | succ t => rw [iteratedFDeriv_succ_const,Pi.zero_apply] at hh; exact hh
  by_cases hd : (freeFrame4 u).det=0
  · have hz : W =ᶠ[𝓝 b] (fun _=>0) := Filter.Eventually.of_forall fun x=>by simp [W,weightedChartTest4,hd]
    change ‖iteratedFDeriv ℝ i W b‖≤_
    rw [hzero hz,norm_zero]; positivity
  have hP : ContDiff ℝ (⊤:ℕ∞) P := orbitChart4_val_contDiff j c hc u hd
  by_cases hPL : P b∈L
  · by_cases hu : u∈K
    · have hq : 0<q := abs_pos.mpr hd
      have hDD : 0<D := abs_pos.mpr hD
      have hSP : ∀ x : V3,S (P x)≠0 := fun x=>(cyclicWeightDen4_chart_pos N j x c hc u hd).ne'
      have hMaps : MapsTo P Set.univ Ω := fun x _=>⟨by change (P x).det≠0; rw [show (P x).det=c from orbitChart4_det j x c hc u]; exact hc,hSP x⟩
      have hDlb : δ^(2*N)*D^N≤S (P b) := by
        change δ^(2*N)*D^N≤cyclicWeightDen4 N (orbitChart4 j b c hc u).val
        rw [orbitChart4_as_conj]
        exact hδb N b c hc hD _
      have hInv := denominator_inverse_bound4 δ D (S (P b)) hδ hDD N hDlb
      let E := J^(n+1)*(max 1 D⁻¹)^(N*(n+1))
      have hE : 0≤E := by unfold E J; positivity
      have h₁ (l : ℕ) (hl : l≤ i) :
          ‖iteratedFDerivWithin ℝ l G Ω (P b)‖≤B*E := by
        rw [iteratedFDerivWithin_of_isOpen l hΩ (hMaps (mem_univ b))]
        apply (hBb l (hl.trans hi) (P b) hPL (hSP b)).trans
        unfold E
        rw [pow_mul,←mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hInv _) hB.le
      have h₂ (l : ℕ) (hl : 1 ≤ l) (_hli : l≤ i) :
          ‖iteratedFDerivWithin ℝ l P Set.univ b‖≤(A*(max 1 q⁻¹))^l := by
        rw [iteratedFDerivWithin_univ]
        exact hAb j c hc u hu hd b l hl
      have hComp := norm_iteratedFDerivWithin_comp_le hG (hP.contDiffOn (s:=Set.univ))
        (by exact_mod_cast (le_top : (i:ℕ∞)≤⊤)) hΩ.uniqueDiffOn uniqueDiffOn_univ hMaps (mem_univ b) h₁ h₂
      rw [iteratedFDerivWithin_univ] at hComp
      have hQ : W=fun x=>q^(2*N-3) • (G ∘ P) x :=
        funext fun x=>weightedChartTest4_eq_quotient f F hFF N hN' j x c hc u hd
      have hQc : ContDiff ℝ (⊤:ℕ∞) (G ∘ P) := chartQuotient_contDiff4 F hF N j c hc u hd
      change ‖iteratedFDeriv ℝ i W b‖≤_
      rw [hQ]
      change ‖iteratedFDeriv ℝ i (q^(2*N-3) • (G ∘ P)) b‖≤_
      rw [iteratedFDeriv_const_smul_apply ((hQc.of_le (by exact_mod_cast (le_top : (i:ℕ∞)≤⊤))).contDiffAt),norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have hqR : q≤max 1 R := (hR ⟨u,hu,rfl⟩).trans (le_max_right _ _)
      have hCancel := pow_cancel_max_inv4 q (max 1 R) hq (le_max_left _ _) hqR (2*N-3) i (by omega)
      apply (mul_le_mul_of_nonneg_left hComp (by positivity)).trans
      rw [mul_pow]
      calc
        _ = (q^(2*N-3)*(max 1 q⁻¹)^i)*((i.factorial:ℝ)*B*E*A^i) := by ring
        _ ≤ (max 1 R)^(2*N-3)*((n.factorial:ℝ)*B*E*A^n) := by
          apply mul_le_mul hCancel _ (by positivity) (by positivity)
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hB.le) hE
          · exact pow_le_pow_right₀ hA hi
          · positivity
          · positivity
        _ = _ := by unfold C E D; ring
    · have hz : W =ᶠ[𝓝 b] (fun _=>0) := Filter.Eventually.of_forall fun x=>by
        have hfz : f (orbitChart4 j x c hc u)=0 := by
          by_contra hn
          exact hu (hSupp j x u hd hn).2
        simp [W,weightedChartTest4,hfz]
      change ‖iteratedFDeriv ℝ i W b‖≤_
      rw [hzero hz,norm_zero]; positivity
  · have hE : ∀ᶠ x in 𝓝 b,P x∈Lᶜ := hP.continuous.continuousAt.eventually_mem (hL.isClosed.isOpen_compl.mem_nhds hPL)
    have hz : W =ᶠ[𝓝 b] (fun _=>0) := by
      filter_upwards [hE] with x hx
      have hfz : f (orbitChart4 j x c hc u)=0 := by
        by_contra hn
        exact hx (hSupp j x u hd hn).1
      simp [W,weightedChartTest4,hfz]
    change ‖iteratedFDeriv ℝ i W b‖≤_
    rw [hzero hz,norm_zero]; positivity

end TruthMines.Results.GL4BeyondEndoscopy
