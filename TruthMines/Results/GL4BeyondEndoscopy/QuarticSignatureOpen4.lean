-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.FullQuarticRootCoverage4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticDiscDetSlice4

/-! # Signature is locally constant on the true regular real coefficient locus

The compact bounded root charts give a direct proof without choosing
a globally ordered or analytically continued root. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Polynomial Matrix
open scoped Classical BigOperators Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3→ℝ
local notation "V4" => Fin 4→ℝ

def fullSignature4 (q : V4) : ℕ :=
  quarticRealSignatureR2 (fun i : Fin 3=>q i.castSucc) (q 3)

def chamberSignature4 (j : Fin 5) : ℕ := if j=0 then 0 else if j=4 then 2 else 1

private theorem split_signature_vieta4 (x : V4) (hD : fullDisc4 (fullQuarticVieta4 false false x)≠0) :
    fullSignature4 (fullQuarticVieta4 false false x)=0 := by
  let q := fullQuarticVieta4 false false x
  have hs : IsSplitQuarticPoint (fun i : Fin 3=>q i.castSucc) (q 3) := by
    refine ⟨hD,?_⟩
    intro z hz
    change Polynomial.aeval z (fullQuarticPolynomial4 q)=0 at hz
    rw [fullQuarticVieta_split_poly4,quarticRootPolynomial4,map_prod] at hz
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
    simp only [map_sub,aeval_X,aeval_C,sub_eq_zero] at hi
    rw [hi]
    exact Complex.ofReal_im _
  exact if_pos hs

private theorem mixed_signature_vieta4 (x : V4) (hD : fullDisc4 (fullQuarticVieta4 false true x)≠0) :
    fullSignature4 (fullQuarticVieta4 false true x)=1 := by
  let q := fullQuarticVieta4 false true x
  have hx : x=![x 0,x 1,x 2,x 3] := by funext i; fin_cases i <;> rfl
  have hd := fullQuarticDisc_mixed4 (x 0) (x 1) (x 2) (x 3)
  rw [←hx] at hd
  have hn : fullDisc4 q<0 := by
    change fullDisc4 q≠0 at hD
    rw [show fullDisc4 q= _ from hd] at hD ⊢
    exact lt_of_le_of_ne (neg_nonpos.mpr (sq_nonneg _)) hD
  have hm : IsMixedQuarticPoint (fun i : Fin 3=>q i.castSucc) (q 3) := hn
  have hs : ¬IsSplitQuarticPoint (fun i : Fin 3=>q i.castSucc) (q 3) :=
    fun hs=>(quarticSignature_mutually_exclusive _ _).1 ⟨hs,hm⟩
  simp [fullSignature4,q,quarticRealSignatureR2,hs,hm]

private theorem elliptic_signature_vieta4 (x : V4) (hD : fullDisc4 (fullQuarticVieta4 true true x)≠0) :
    fullSignature4 (fullQuarticVieta4 true true x)=2 := by
  let q := fullQuarticVieta4 true true x
  have hx : x=![x 0,x 1,x 2,x 3] := by funext i; fin_cases i <;> rfl
  have hd := fullQuarticDisc_elliptic4 (x 0) (x 1) (x 2) (x 3)
  rw [←hx] at hd
  have h1 : x 1≠0 := by
    intro h; apply hD; rw [hd,h]; ring
  have h3 : x 3≠0 := by
    intro h; apply hD; rw [hd,h]; ring
  have he : IsEllipticQuarticPoint (fun i : Fin 3=>q i.castSucc) (q 3) := by
    refine ⟨hD,fun t ht=>?_⟩
    change (fullQuarticPolynomial4 q).eval t=0 at ht
    rw [fullQuarticVieta_poly4,Polynomial.eval_mul] at ht
    simp only [pairedQuadratic4,quadraticRootPair4,ite_true,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at ht
    have hA : 0<t^2-(2*x 0)*t+(x 0^2+x 1^2) := by nlinarith [sq_pos_of_ne_zero h1,sq_nonneg (t-x 0)]
    have hB : 0<t^2-(2*x 2)*t+(x 2^2+x 3^2) := by nlinarith [sq_pos_of_ne_zero h3,sq_nonneg (t-x 2)]
    exact (mul_pos hA hB).ne' ht
  have hs : ¬IsSplitQuarticPoint (fun i : Fin 3=>q i.castSucc) (q 3) :=
    fun hs=>(quarticSignature_mutually_exclusive _ _).2.1 ⟨hs,he⟩
  have hm : ¬IsMixedQuarticPoint (fun i : Fin 3=>q i.castSucc) (q 3) :=
    fun hm=>(quarticSignature_mutually_exclusive _ _).2.2 ⟨hm,he⟩
  simp [fullSignature4,q,quarticRealSignatureR2,hs,hm]

theorem chamberSignature4_vieta (j : Fin 5) (x : V4)
    (hD : fullDisc4 (quarticChamberVieta4 j x)≠0) :
    fullSignature4 (quarticChamberVieta4 j x)=chamberSignature4 j := by
  fin_cases j
  · exact split_signature_vieta4 x hD
  · exact mixed_signature_vieta4 x hD
  · exact mixed_signature_vieta4 x hD
  · exact mixed_signature_vieta4 x hD
  · exact elliptic_signature_vieta4 x hD

theorem fullSignature4_eventuallyEq (q : V4) (hD : fullDisc4 q≠0) (hc : q 3≠0) :
    fullSignature4 =ᶠ[𝓝 q] fun _=>fullSignature4 q := by
  let R := 1+‖q‖
  have hR : 0≤R := by positivity
  have hBound : ∀ᶠ x : V4 in 𝓝 q,x∈quarticRootBox4 R := by
    have h := Metric.ball_mem_nhds q (by norm_num : 0<(1:ℝ))
    filter_upwards [h] with x hx
    apply rootBox_of_bounds4
    intro i
    have hn : ‖x-q‖<1 := by simpa [Metric.mem_ball,dist_eq_norm] using hx
    have hi := norm_le_pi_norm (x-q) i
    have hi' := norm_le_pi_norm q i
    have ht := abs_add_le (x i-q i) (q i)
    simp only [sub_add_cancel] at ht
    change |x i-q i|≤‖x-q‖ at hi
    change |q i|≤‖q‖ at hi'
    unfold R
    linarith
  let K (j : Fin 5) := quarticChamberVieta4 j '' quarticRootChamber4 j (1+R)
  let B := ⋃ (j : Fin 5), if chamberSignature4 j≠fullSignature4 q then K j else ∅
  have hB : IsCompact B := isCompact_iUnion fun j=>by
    split_ifs
    · exact (isCompact_quarticRootChamber4 j _).image (quarticChamberVieta_continuous4 j)
    · exact isCompact_empty
  have hnB : q∉B := by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases hh : chamberSignature4 j≠fullSignature4 q
    · rw [ite_eq_left hh] at hj
      obtain ⟨x,hx,hxq⟩ := hj
      exact hh ((chamberSignature4_vieta j x (hxq.symm ▸ hD)).symm.trans (congrArg fullSignature4 hxq))
    · simp [hh] at hj
  have hDB : ∀ᶠ x : V4 in 𝓝 q,fullDisc4 x≠0 :=
    (isOpen_ne_fun continuous_fullDisc4 continuous_const).mem_nhds hD
  have hcB : ∀ᶠ x : V4 in 𝓝 q,x 3≠0 :=
    (isOpen_ne_fun (continuous_apply 3) continuous_const).mem_nhds hc
  filter_upwards [hBound,hDB,hcB,hB.isClosed.isOpen_compl.mem_nhds hnB] with x hx hd hcx hnot
  obtain ⟨j,r,hr,he⟩ := fullQuarticRootCoverage4 x R hR hx hd hcx
  have hs := chamberSignature4_vieta j r (he.symm ▸ hd)
  rw [he] at hs
  rw [hs]
  by_contra! hne
  exact hnot (mem_iUnion.mpr ⟨j,by rw [ite_eq_left hne]; exact ⟨r,hr,he⟩⟩)

theorem quarticRealSignatureR2_eventuallyEq (b : V3) (c : ℝ) (hc : c≠0) (hD : quarticDiscPoly b c≠0) :
    (fun x : V3=>quarticRealSignatureR2 x c) =ᶠ[𝓝 b] fun _=>quarticRealSignatureR2 b c := by
  let Q (x : V3) : V4 := fun i=>Fin.lastCases c x i
  have hQ : Continuous Q := by apply continuous_pi; intro i; fin_cases i <;> first | exact continuous_const | exact continuous_apply _
  have hLast (x : V3) : Q x 3=c := by
    change Fin.lastCases c x (Fin.last 3)=c
    exact Fin.lastCases_last
  have hInit (x : V3) : (fun i : Fin 3=>Q x i.castSucc)=x := by
    funext i
    simp [Q]
  have hDisc : fullDisc4 (Q b)=quarticDiscPoly b c := by unfold fullDisc4; rw [hInit,hLast]
  have hSig (x : V3) : fullSignature4 (Q x)=quarticRealSignatureR2 x c := by
    unfold fullSignature4
    rw [hInit,hLast]
  have h := fullSignature4_eventuallyEq (Q b) (hDisc.symm ▸ hD) (hLast b ▸ hc)
  have he := hQ.continuousAt.eventually h
  filter_upwards [he] with x hx
  rwa [hSig,hSig] at hx

end TruthMines.Results.GL4BeyondEndoscopy
