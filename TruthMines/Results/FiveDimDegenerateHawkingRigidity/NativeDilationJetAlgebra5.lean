/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeDilationActualMetric5
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- A finite coordinate jet extension at time zero. Unlike a full
spacetime extension of the rapidly oscillating family, only its
actual coordinate derivatives restricted to the zero-time slice are
extended. The ordinary smoothness hypothesis is required on every
nonzero scale. -/
structure NativeDilationJetUpTo5 (S : CompactT2HorizonShell3) (U : Set DilationParam5)
    (n : ℕ) (F : ℝ→Vec5→ℝ) : Prop where
  smooth : ∀ h∈Ioo (-1:ℝ) 1,h≠0→ContDiffOn ℝ (⊤ : ℕ∞) (F h) S.collarDomain5
  extend : ∀ L : List (Fin 5),L.length≤n→∃ Q : DilationParam5→ℝ,
    ContinuousOn Q U ∧ ∀ p∈U,p.1≠0→p.2 0=0→iterPderiv5 L (F p.1) p.2=Q p

namespace NativeDilationJetUpTo5

variable {S : CompactT2HorizonShell3} {U : Set DilationParam5}
    {F G : ℝ→Vec5→ℝ} {n m : ℕ}

lemma mono (hF : NativeDilationJetUpTo5 S U n F) (hm : m≤n) :
    NativeDilationJetUpTo5 S U m F :=
  ⟨hF.smooth,fun L h=>hF.extend L (h.trans hm)⟩

lemma const (S : CompactT2HorizonShell3) (U : Set DilationParam5) (n : ℕ) (c : ℝ) :
    NativeDilationJetUpTo5 S U n (fun _ _=>c) := by
  refine ⟨fun _ _ _=>contDiffOn_const,fun L _=>?_⟩
  cases L with
  | nil => exact ⟨fun _=>c,continuousOn_const,fun _ _ _ _=>rfl⟩
  | cons i L =>
    refine ⟨fun _=>0,continuousOn_const,fun p _ _ _=>?_⟩
    have he : iterPderiv5 [i] (fun _=>c)=fun _=>0 := funext fun z=>pderiv5_const i c z
    rw [iterPderiv5_perm isOpen_univ (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : Vec5=>c) univ)
      (List.perm_append_singleton i L).symm (mem_univ p.2),iterPderiv5_append,he]
    exact iterPderiv5_const L p.2

lemma congr_on (hF : NativeDilationJetUpTo5 S U n F)
    (hU : U⊆nativeDilationParamDomain5 S)
    (he : ∀ h∈Ioo (-1:ℝ) 1,h≠0→EqOn (F h) (G h) S.collarDomain5) :
    NativeDilationJetUpTo5 S U n G := by
  refine ⟨fun h hh hn=>(hF.smooth h hh hn).congr (he h hh hn).symm,fun L hL=>?_⟩
  obtain ⟨Q,hQ,hEq⟩ := hF.extend L hL
  refine ⟨Q,hQ,fun p hp hn hx=>?_⟩
  have hev : G p.1=ᶠ[𝓝 p.2] F p.1 := by
    filter_upwards [S.isOpen_collarDomain5.mem_nhds (hU hp).2] with z hz
    exact (he p.1 (hU hp).1 hn hz).symm
  rw [iterPderiv5_congr_nhds L hev]
  exact hEq p hp hn hx

lemma add (hF : NativeDilationJetUpTo5 S U n F) (hG : NativeDilationJetUpTo5 S U n G)
    (hU : U⊆nativeDilationParamDomain5 S) :
    NativeDilationJetUpTo5 S U n (fun h x=>F h x+G h x) := by
  refine ⟨fun h hh hn=>(hF.smooth h hh hn).add (hG.smooth h hh hn),fun L hL=>?_⟩
  obtain ⟨Q,hQ,hEq⟩ := hF.extend L hL
  obtain ⟨R,hR,hEr⟩ := hG.extend L hL
  refine ⟨fun p=>Q p+R p,hQ.add hR,fun p hp hn hx=>?_⟩
  rw [iterPderiv5_add S.isOpen_collarDomain5 (hF.smooth _ (hU hp).1 hn)
    (hG.smooth _ (hU hp).1 hn) L (hU hp).2,hEq p hp hn hx,hEr p hp hn hx]

lemma pderiv (hF : NativeDilationJetUpTo5 S U (n+1) F) (i : Fin 5) :
    NativeDilationJetUpTo5 S U n (fun h=>pderiv5 i (F h)) := by
  refine ⟨fun h hh hn=>contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 (hF.smooth h hh hn) i,
    fun L hL=>?_⟩
  obtain ⟨Q,hQ,hEq⟩ := hF.extend (L++[i]) (by simp; omega)
  refine ⟨Q,hQ,fun p hp hn hx=>?_⟩
  have he := hEq p hp hn hx
  rw [iterPderiv5_append] at he
  exact he

lemma mul (hF : NativeDilationJetUpTo5 S U n F) (hG : NativeDilationJetUpTo5 S U n G)
    (hU : U⊆nativeDilationParamDomain5 S) :
    NativeDilationJetUpTo5 S U n (fun h x=>F h x*G h x) := by
  induction n generalizing F G with
  | zero =>
    refine ⟨fun h hh hn=>(hF.smooth h hh hn).mul (hG.smooth h hh hn),fun L hL=>?_⟩
    have hnil : L=[] := List.length_eq_zero_iff.mp (by omega)
    subst L
    obtain ⟨Q,hQ,hEq⟩ := hF.extend [] (by simp)
    obtain ⟨R,hR,hEr⟩ := hG.extend [] (by simp)
    refine ⟨fun p=>Q p*R p,hQ.mul hR,fun p hp hn hx=>?_⟩
    change F p.1 p.2*G p.1 p.2=_
    rw [show F p.1 p.2=Q p from hEq p hp hn hx,show G p.1 p.2=R p from hEr p hp hn hx]
  | succ n ih =>
    refine ⟨fun h hh hn=>(hF.smooth h hh hn).mul (hG.smooth h hh hn),fun L hL=>?_⟩
    cases L with
    | nil =>
      obtain ⟨Q,hQ,hEq⟩ := hF.extend [] (by simp)
      obtain ⟨R,hR,hEr⟩ := hG.extend [] (by simp)
      refine ⟨fun p=>Q p*R p,hQ.mul hR,fun p hp hn hx=>?_⟩
      change F p.1 p.2*G p.1 p.2=_
      rw [show F p.1 p.2=Q p from hEq p hp hn hx,show G p.1 p.2=R p from hEr p hp hn hx]
    | cons i L =>
      have h₁ := ih (hF.pderiv i) (hG.mono (by omega : n≤n+1))
      have h₂ := ih (hF.mono (by omega : n≤n+1)) (hG.pderiv i)
      obtain ⟨Q,hQ,hEq⟩ := h₁.extend L (by simp only [List.length_cons] at hL; omega)
      obtain ⟨R,hR,hEr⟩ := h₂.extend L (by simp only [List.length_cons] at hL; omega)
      refine ⟨fun p=>Q p+R p,hQ.add hR,fun p hp hn hx=>?_⟩
      rw [iterPderiv5_cons_mul S.isOpen_collarDomain5 i L (hF.smooth _ (hU hp).1 hn)
        (hG.smooth _ (hU hp).1 hn) (hU hp).2,hEq p hp hn hx,hEr p hp hn hx]

lemma neg (hF : NativeDilationJetUpTo5 S U n F) (hU : U⊆nativeDilationParamDomain5 S) :
    NativeDilationJetUpTo5 S U n (fun h x=> -F h x) :=
  ((const S U n (-1)).mul hF hU).congr_on hU fun _ _ _ _ _=>by ring

lemma sub (hF : NativeDilationJetUpTo5 S U n F) (hG : NativeDilationJetUpTo5 S U n G)
    (hU : U⊆nativeDilationParamDomain5 S) :
    NativeDilationJetUpTo5 S U n (fun h x=>F h x-G h x) :=
  (hF.add (hG.neg hU) hU).congr_on hU fun _ _ _ _ _=>by ring

lemma sum {ι : Type*} {f : ι→ℝ→Vec5→ℝ} (s : Finset ι)
    (h : ∀ i∈s,NativeDilationJetUpTo5 S U n (f i)) (hU : U⊆nativeDilationParamDomain5 S) :
    NativeDilationJetUpTo5 S U n (fun t x=>∑ i∈s,f i t x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const S U n 0
  | cons i s hi ih =>
    exact ((h i (Finset.mem_cons_self _ _)).add (ih fun j hj=>h j (Finset.mem_cons_of_mem hj)) hU).congr_on hU
      fun t _ _ x _=>(Finset.sum_cons (f:=fun i=>f i t x) hi).symm

lemma prod {ι : Type*} {f : ι→ℝ→Vec5→ℝ} (s : Finset ι)
    (h : ∀ i∈s,NativeDilationJetUpTo5 S U n (f i)) (hU : U⊆nativeDilationParamDomain5 S) :
    NativeDilationJetUpTo5 S U n (fun t x=>∏ i∈s,f i t x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const S U n 1
  | cons i s hi ih =>
    exact ((h i (Finset.mem_cons_self _ _)).mul (ih fun j hj=>h j (Finset.mem_cons_of_mem hj)) hU).congr_on hU
      fun t _ _ x _=>(Finset.prod_cons (f:=fun i=>f i t x) hi).symm

/-- Scalar reciprocals preserve every finite jet extension as long as
the actual family is nonzero and the limiting order-zero extension
is nonzero. The inverse derivative is derived before induction. -/
lemma inv (hF : NativeDilationJetUpTo5 S U n F) (hU : U⊆nativeDilationParamDomain5 S)
    (hnz : ∀ h∈Ioo (-1:ℝ) 1,h≠0→∀ x∈S.collarDomain5,F h x≠0)
    {Q : DilationParam5→ℝ}
    (hQ : ContinuousOn Q U)
    (hEq : ∀ p∈U,p.1≠0→p.2 0=0→F p.1 p.2=Q p)
    (hQnz : ∀ p∈U,Q p≠0) :
    NativeDilationJetUpTo5 S U n (fun h x=>(F h x)⁻¹) := by
  have hs : ∀ h∈Ioo (-1:ℝ) 1,h≠0→ContDiffOn ℝ (⊤ : ℕ∞) (fun x=>(F h x)⁻¹) S.collarDomain5 :=
    fun h hh hn=>(hF.smooth h hh hn).inv (hnz h hh hn)
  have hD (h : ℝ) (hh : h∈Ioo (-1:ℝ) 1) (hn : h≠0) (i : Fin 5) (x : Vec5)
      (hx : x∈S.collarDomain5) :
      pderiv5 i (fun z=>(F h z)⁻¹) x= -((F h x)⁻¹*(F h x)⁻¹*pderiv5 i (F h) x) := by
    have hd := (((hF.smooth h hh hn).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    unfold pderiv5 Coordinate.partialAlong
    have he := (hasFDerivAt_inv (hnz h hh hn x hx)).comp x hd
    change HasFDerivAt (fun z=>(F h z)⁻¹) _ x at he
    rw [he.fderiv,ContinuousLinearMap.comp_apply]
    simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,pow_two]
    ring
  induction n with
  | zero =>
    refine ⟨hs,fun L hL=>?_⟩
    have hnil : L=[] := List.length_eq_zero_iff.mp (by omega)
    subst L
    exact ⟨fun p=>(Q p)⁻¹,hQ.inv₀ hQnz,fun p hp hn hx=>by simp only [iterPderiv5,hEq p hp hn hx]⟩
  | succ n ih =>
    have hsmall := ih (hF.mono (by omega : n≤n+1))
    refine ⟨hs,fun L hL=>?_⟩
    cases L with
    | nil =>
      exact ⟨fun p=>(Q p)⁻¹,hQ.inv₀ hQnz,fun p hp hn hx=>by simp only [iterPderiv5,hEq p hp hn hx]⟩
    | cons i L =>
      have hprod := (((hsmall.mul hsmall hU).mul (hF.pderiv i) hU).neg hU)
      obtain ⟨R,hR,hEr⟩ := hprod.extend L (by simp only [List.length_cons] at hL; omega)
      refine ⟨R,hR,fun p hp hn hx=>?_⟩
      have hperm : (i::L).Perm (L++[i]) := (List.perm_append_singleton i L).symm
      rw [iterPderiv5_perm S.isOpen_collarDomain5 (hs _ (hU hp).1 hn) hperm (hU hp).2,iterPderiv5_append]
      have he : iterPderiv5 [i] (fun x=>(F p.1 x)⁻¹)=ᶠ[𝓝 p.2]
          fun x=> -((F p.1 x)⁻¹*(F p.1 x)⁻¹*pderiv5 i (F p.1) x) := by
        filter_upwards [S.isOpen_collarDomain5.mem_nhds (hU hp).2] with x hx
        exact hD p.1 (hU hp).1 hn i x hx
      rw [iterPderiv5_congr_nhds L he]
      exact hEr p hp hn hx

end NativeDilationJetUpTo5

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
