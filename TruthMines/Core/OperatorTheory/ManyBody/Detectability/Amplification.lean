module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import TruthMines.Core.OperatorTheory.ManyBody.Detectability.WindowLayers

/-!
# Spectral gap amplification of finite open spin chains

Anshu, Arad and Vidick, Physical Review B 93 (2016), 205142, Theorem 1 and Equation (8).
The headline applies to every even window width on the existing exact spin-support model.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace TruthMines.Core.OperatorTheory.ManyBody

namespace Detectability.Internal.Construction

open Detectability.Internal.Transfer

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
open Detectability.Internal.Words Detectability.Internal.Energy Detectability.Internal.Filters
open Detectability.Internal.Layers Detectability.Internal.FineChain Detectability.Internal.Ground

variable {n : ℕ} {d : Fin n → ℕ}


open Detectability.Internal.Windows

/-- The original windows start at sites 0, q, 2*q, ... (zero-based).
The shifted partition's auxiliary clipped prefix has corresponding index zero
and is removed from the Hamiltonian itself. -/
noncomputable def sourceShiftedLayer (q : ℕ) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x) : List (SpinOp d) :=
  ((windowIndices n q q).toList.filter (fun b => decide (b ≠ 0))).map
    (fun b => windowProjector q q b Q hQ hd)

private theorem sourceShiftedLayer_mem (q : ℕ) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    {P : SpinOp d} (hp : P ∈ sourceShiftedLayer q Q hQ hd) :
    P ∈ windowLayer q q Q hQ hd := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨b, (List.mem_filter.mp hb).1, rfl⟩

private theorem shifted_prefix_subset (q : ℕ) (hq : 0 < q) :
    windowSites n q q 0 ⊆ windowSites n q 0 0 := by
  intro x hx
  have h := window_mem.mp hx
  change (x.val+q)/(2*q)=0 at h
  have hxq := (Nat.div_lt_iff_lt_mul (by omega : 0<2*q)).mp
    (show (x.val+q)/(2*q) < 1 from h ▸ Nat.zero_lt_one)
  have hx' : x.val < 2*q := by omega
  exact window_mem.mpr (by simpa [windowNumber] using Nat.div_eq_of_lt hx')

private theorem prefix_projector_mul (q : ℕ) (hq : 0 < q) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i) (Q i)) (hiQ : ∀ i, Q i*Q i=Q i) :
    windowProjector q q 0 Q hQ hd * windowProjector q 0 0 Q hQ hd =
      windowProjector q 0 0 Q hQ hd := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec]
  apply (windowProjector_fixed_iff q q 0 Q hQ hd hs hiQ _).mpr
  intro i hi
  have hi' : i ∈ internalBonds n q 0 0 :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
      (Finset.mem_filter.mp hi).2.trans (shifted_prefix_subset q hq)⟩
  refine (windowProjector_fixed_iff q 0 0 Q hQ hd hs hiQ _).mp ?_ i hi'
  rw [Matrix.mulVec_mulVec, (windowProjector_projection q 0 0 Q hQ hd).isIdempotentElem.eq]

set_option maxHeartbeats 550000 in
private theorem prefix_absorbed_by_ordinary (q : ℕ) (hq : 0 < q) (hn : 0 < n)
    (Q : ℕ → SpinOp d) (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i) (Q i)) (hiQ : ∀ i, Q i*Q i=Q i) :
    windowProjector q q 0 Q hQ hd * (windowLayer q 0 Q hQ hd).prod =
      (windowLayer q 0 Q hQ hd).prod := by
  have h0 : 0 ∈ windowIndices n q 0 := Finset.mem_image.mpr
    ⟨⟨0, hn⟩, Finset.mem_univ _, by simp [windowNumber]⟩
  let P := windowProjector q q 0 Q hQ hd
  let W : ℕ → SpinOp d := fun b => windowProjector q 0 b Q hQ hd
  let xs := (windowIndices n q 0).toList
  change P * word W xs = word W xs
  have hlocal : P * W 0 = W 0 := prefix_projector_mul q hq Q hQ hd hs hiQ
  have hcomm (c : ℕ) (_ : c ∈ xs) (hc : c ≠ 0) : Commute P (W c) := by
    have hdis : Disjoint (windowSites n q q 0) (windowSites n q 0 c) :=
      (window_disjoint n q 0 hc.symm).mono (shifted_prefix_subset q hq) le_rfl
    exact (windowProjector_supported q q 0 Q hQ hd).commute
      (windowProjector_supported q 0 c Q hQ hd) hdis
  exact absorb_word_of_mem P W xs (b := 0) (Finset.mem_toList.mpr h0) hlocal hcomm

private theorem word_filter_zero_of_absorbed {M : Type*} [Monoid M]
    (P : ℕ → M) (A : M) (xs : List ℕ)
    (hA : P 0 * A = A) (hc : ∀ c ∈ xs, Commute (P 0) (P c)) :
    word P xs * A = word P (xs.filter (fun b => decide (b ≠ 0))) * A := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    have ht := ih (fun b hb => hc b (List.mem_cons_of_mem c hb))
    by_cases h : c = 0
    · subst c
      have hcomm := commute_word P (P 0) xs (fun b hb => hc b (List.mem_cons_of_mem 0 hb))
      have he : (P 0 * word P xs) * A = _ := calc
        (P 0 * word P xs) * A = word P xs * (P 0 * A) := by rw [hcomm.eq, mul_assoc]
        _ = word P (xs.filter (fun b => decide (b ≠ 0))) * A := by rw [hA, ht]
      simpa [word] using he
    · have he := congrArg (fun Z => P c * Z) ht
      simpa [word, h, mul_assoc] using he

set_option maxHeartbeats 550000 in
/-- The extra prefix may be used in the polynomial argument, but it has
no effect on the coarse detectability product. -/
private theorem prefix_does_not_change_pass (q : ℕ) (hq : 0 < q)
    (Q : ℕ → SpinOp d) (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i) (Q i)) (hiQ : ∀ i, Q i*Q i=Q i) :
    (windowLayer q q Q hQ hd).prod * (windowLayer q 0 Q hQ hd).prod =
      (sourceShiftedLayer q Q hQ hd).prod * (windowLayer q 0 Q hQ hd).prod := by
  by_cases hn : 0 < n
  · let P : ℕ → SpinOp d := fun b => windowProjector q q b Q hQ hd
    let R := (windowLayer q 0 Q hQ hd).prod
    let xs := (windowIndices n q q).toList
    change word P xs * R = word P (xs.filter (fun b => decide (b ≠ 0))) * R
    have hA : P 0 * R = R := prefix_absorbed_by_ordinary q hq hn Q hQ hd hs hiQ
    have hComm (b : ℕ) (_ : b ∈ xs) : Commute (P 0) (P b) := by
      by_cases he : 0 = b
      · subst b; exact Commute.refl _
      · exact (windowProjector_supported q q 0 Q hQ hd).commute
          (windowProjector_supported q q b Q hQ hd) (window_disjoint n q q he)
    exact word_filter_zero_of_absorbed P R xs hA hComm
  · have he : n = 0 := by omega
    have h0 : windowIndices n q q = ∅ := by subst n; simp [windowIndices]
    simp only [windowLayer, sourceShiftedLayer, h0, Finset.toList_empty, List.filter_nil,
      List.map_nil]

/-- The strength-three two-layer norm defect estimate uses only
the original Eq. (8) windows, not the auxiliary shifted prefix. -/
private theorem source_staggered_coarse_energy (q : ℕ) (hq : 0 < q)
    (Q : ℕ → SpinOp d) (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i) (Q i)) (hiQ : ∀ i, Q i*Q i=Q i) :
    let L := (windowLayer q q Q hQ hd).prod
    let R := windowLayer q 0 Q hQ hd
    1 - star (L*R.prod)*(L*R.prod) ≤
      (3 : ℕ) • (((sourceShiftedLayer q Q hQ hd).map fun P => 1-P).sum+
        (R.map fun P => 1-P).sum) := by
  dsimp only
  rw [prefix_does_not_change_pass q hq Q hQ hd hs hiQ]
  exact spin_coarse_norm_defect _ _
    (fun _ h => windowLayer_proj q q Q hQ hd (sourceShiftedLayer_mem q Q hQ hd h))
    (fun _ => windowLayer_proj q 0 Q hQ hd)
    (fun _ hp _ hr => windowLayer_commutes q q Q hQ hd
      (sourceShiftedLayer_mem q Q hQ hd hp) (sourceShiftedLayer_mem q Q hQ hd hr))
    (fun _ hp _ hr => windowLayer_commutes q 0 Q hQ hd hp hr)


/-- The Hamiltonian from the two actual layers of Equation (8) windows. -/
noncomputable def staggeredHamiltonian (q : ℕ) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x) : SpinOp d :=
  ((sourceShiftedLayer q Q hQ hd).map (fun P => 1-P)).sum +
    ((windowLayer q 0 Q hQ hd).map (fun P => 1-P)).sum

set_option maxHeartbeats 600000 in
/-- The exact Chebyshev quantitative bound for the realized open-chain
coarse-graining. The fine and coarse Hamiltonians have the same kernel,
as proved separately by staggered_ground_exact. -/
theorem staggered_gap_amplification (q : ℕ) (hq : 0 < q) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i) (Q i)) (hiQ : ∀ i, Q i*Q i=Q i)
    (hout : ∀ i, n ≤ i+1 → Q i=0) {γ : ℝ} (hγ : 0 < γ)
    (hgap : γ • (1-chainGround Q hQ hd) ≤ fineHamiltonian Q) :
    (1 - ((normalizer (q/2) (4/(4+γ)))⁻¹)^2 : ℝ) • (1-chainGround Q hQ hd)
      ≤ (3 : ℕ) • staggeredHamiltonian q Q hQ hd := by
  let _ : Nonempty (SpinWord d) := ⟨fun i => ⟨0, hd i⟩⟩
  let P : ℕ → SpinOp d := fun i => 1-Q i
  let X := word P (bondsByParity n 0)
  let Y := word P (bondsByParity n 1)
  let D := Y*X
  let G := chainGround Q hQ hd
  let L := (windowLayer q q Q hQ hd).prod
  let R := (windowLayer q 0 Q hQ hd).prod
  have hD1 : D*G=G := by
    change (Y*X)*G=G
    rw [mul_assoc, (chainGround_fineLayer 0 Q hQ hd hs hiQ).1,
      (chainGround_fineLayer 1 Q hQ hd hs hiQ).1]
  have hD2 : G*D=G := by
    change G*(Y*X)=G
    rw [← mul_assoc, (chainGround_fineLayer 1 Q hQ hd hs hiQ).2,
      (chainGround_fineLayer 0 Q hQ hd hs hiQ).2]
  have hL := chainGround_coarseLayer q q Q hQ hd hs hiQ
  have hR := chainGround_coarseLayer q 0 Q hQ hd hs hiQ
  have hFine : star D * fineHamiltonian Q * D ≤ (4 : ℝ) • (1-star D*D) := by
    have hf := physical_fine_energy Q hQ hiQ hs
    dsimp only at hf
    rw [physical_energy_split Q] at hf
    rw [show (4 : ℝ) • (1-star D*D) = (4 : ℕ) • (1-star D*D) from
      Nat.cast_smul_eq_nsmul ℝ 4 _]
    exact hf
  have hP (i) : IsStarProjection (P i) := by
    have hQi : IsStarProjection (Q i) := ⟨hiQ i, (hQ i).isHermitian.isSelfAdjoint⟩
    exact hQi.one_sub
  have hPL (r : ℕ) (hr : r%2=r) :
      IsStarProjection (word P (bondsByParity n r)) := by
    apply isStarProjection_prod
    · intro Z hZ
      obtain ⟨i,-,rfl⟩ := List.mem_map.mp hZ
      exact hP i
    · intro Z hZ W hW
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hZ
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hW
      exact native_layer_commutes P _ (complement_supported Q hs) r
        (fun _ hi' => (mem_bondsByParity hi').trans hr.symm) i hi j hj
  have hPX : IsStarProjection X := hPL 0 (by decide)
  have hPY : IsStarProjection Y := hPL 1 (by decide)
  have hGram : star D*D=X*Y*X := by
    change star (Y*X)*(Y*X)=_
    rw [star_mul,hPX.isSelfAdjoint.star_eq,hPY.isSelfAdjoint.star_eq]
    calc
      _ = X*(Y*Y)*X := by simp only [mul_assoc]
      _ = _ := by rw [show Y*Y=Y from hPY.isIdempotentElem]
  have hh : (0 : ℝ) < 4/(4+γ) := div_pos (by norm_num) (by linarith)
  have hh' : (4/(4+γ) : ℝ) ≤ 1 := (div_le_iff₀ (by linarith : 0 < 4+γ)).mpr (by linarith)
  have hSand : L*cfc (windowFilter (q/2) (4/(4+γ))).eval (star D*D)*R=L*R := by
    rw [hGram]
    exact physical_staggered_chebyshev q Q hQ hd hs hiQ hout hh hh'
  exact gap_from_passes (q/2) D L R G (fineHamiltonian Q) (staggeredHamiltonian q Q hQ hd) hγ
    (chainGround_projection Q hQ hd) (windowLayer_product_proj q q Q hQ hd)
    (windowLayer_product_proj q 0 Q hQ hd) hD1 hD2 hL.1 hL.2 hR.1 hR.2 hgap hFine
    (source_staggered_coarse_energy q hq Q hQ hd hs hiQ) hSand

end Detectability.Internal.Construction

namespace Detectability.Internal.Construction

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
open Detectability.Internal.Words Detectability.Internal.Windows Detectability.Internal.Layers
open Detectability.Internal.Ground

section Kernel

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Op" => Matrix I I ℂ

theorem sum_projector_penalties_kernel (xs : List Op) (v : I → ℂ)
    (hx : ∀ P ∈ xs, IsStarProjection P) :
    ((xs.map fun P => 1-P).sum *ᵥ v = 0) ↔ ∀ P ∈ xs, P *ᵥ v=v := by
  induction xs with
  | nil => simp
  | cons P xs ih =>
    let A : Op := 1-P
    let B : Op := (xs.map fun R => 1-R).sum
    have htail R (hi : R ∈ xs) : IsStarProjection R := hx R (List.mem_cons_of_mem P hi)
    have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hx P (by simp)).one_sub.nonneg
    have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp <| List.sum_nonneg fun R hR => by
      obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hR
      exact (htail S hS).one_sub.nonneg
    have hiff := ih htail
    constructor
    · intro h0
      change (A+B) *ᵥ v=0 at h0
      have hdot : star v ⬝ᵥ ((A+B) *ᵥ v) = 0 := by rw [h0,dotProduct_zero]
      rw [Matrix.add_mulVec,dotProduct_add] at hdot
      have hzero : star v ⬝ᵥ (A *ᵥ v)=0 :=
        le_antisymm ((le_add_of_nonneg_right (hB.dotProduct_mulVec_nonneg v)).trans_eq hdot)
          (hA.dotProduct_mulVec_nonneg v)
      have hAv := (hA.dotProduct_mulVec_zero_iff).mp hzero
      have hBv : B *ᵥ v=0 := by simpa only [Matrix.add_mulVec,hAv,zero_add] using h0
      have hPv : P *ᵥ v=v := by
        change (1-P)*ᵥv=0 at hAv
        rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at hAv
        exact hAv.symm
      intro R hR
      rcases List.mem_cons.mp hR with rfl | hR
      · exact hPv
      · exact hiff.mp hBv R hR
    · intro h
      have hAv : A *ᵥ v=0 := by
        change (1-P)*ᵥv=0
        rw [Matrix.sub_mulVec,Matrix.one_mulVec,h P (by simp),sub_self]
      have hBv : B *ᵥ v=0 := hiff.mpr fun R hR => h R (List.mem_cons_of_mem P hR)
      change (A+B) *ᵥv=0
      rw [Matrix.add_mulVec,hAv,hBv,zero_add]

end Kernel

variable {n : ℕ} {d : Fin n → ℕ}

set_option maxHeartbeats 550000 in
/-- The coarse sum of genuine window penalties has precisely the fine kernel. -/
theorem staggered_hamiltonian_same_kernel (q : ℕ) (hq : 0 < q) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i) (Q i)) (hiQ : ∀ i, Q i*Q i=Q i)
    (v : SpinWord d → ℂ) :
    staggeredHamiltonian q Q hQ hd *ᵥ v=0 ↔ chainGround Q hQ hd *ᵥ v=v := by
  let L := sourceShiftedLayer q Q hQ hd
  let R := windowLayer q 0 Q hQ hd
  have hproj (P) (hP : P ∈ L++R) : IsStarProjection P := by
    rcases List.mem_append.mp hP with hL | hR
    · exact windowLayer_proj q q Q hQ hd (sourceShiftedLayer_mem q Q hQ hd hL)
    · exact windowLayer_proj q 0 Q hQ hd hR
  have hcoarse : staggeredHamiltonian q Q hQ hd = ((L++R).map fun P => 1-P).sum := by
    simp only [List.map_append,List.sum_append,staggeredHamiltonian,L,R]
  rw [hcoarse, sum_projector_penalties_kernel _ v hproj]
  have hw := staggered_ground_exact q hq Q hQ hd hs hiQ v
  constructor
  · intro hp
    apply hw.mpr
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · apply hp
      apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨b,Finset.mem_toList.mpr hb,rfl⟩)
    · by_cases he : b = 0
      · subst b
        obtain ⟨x, _, _⟩ := Finset.mem_image.mp hb
        have hnx := x.isLt
        have h0 : 0 ∈ windowIndices n q 0 := Finset.mem_image.mpr
          ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [windowNumber]⟩
        have hfix : windowProjector q 0 0 Q hQ hd *ᵥ v = v :=
          hp _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨0,Finset.mem_toList.mpr h0,rfl⟩)))
        calc
          windowProjector q q 0 Q hQ hd *ᵥ v =
              windowProjector q q 0 Q hQ hd *ᵥ (windowProjector q 0 0 Q hQ hd *ᵥ v) :=
            congrArg (fun z => windowProjector q q 0 Q hQ hd *ᵥ z) hfix.symm
          _ = windowProjector q 0 0 Q hQ hd *ᵥ v := by
            rw [Matrix.mulVec_mulVec, prefix_projector_mul q hq Q hQ hd hs hiQ]
          _ = v := hfix
      · apply hp
        exact List.mem_append.mpr (.inl (List.mem_map.mpr
          ⟨b, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hb, by simp [he]⟩, rfl⟩))
  · intro hv P hp
    have hh := hw.mp hv
    rcases List.mem_append.mp hp with hp' | hp'
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp'
      exact hh.2 b (Finset.mem_toList.mp (List.mem_filter.mp hb).1)
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp'
      exact hh.1 b (Finset.mem_toList.mp hb)

end Detectability.Internal.Construction

namespace Detectability.Internal.Construction

open Polynomial Polynomial.Chebyshev Real
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
open Detectability.Internal.Filters Detectability.Internal.Ground Detectability.Internal.Words

variable {n : ℕ} {d : Fin n → ℕ}

private theorem sqrt_half_le_arcosh {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ ≤ 2) :
    Real.sqrt (γ/2) ≤ Real.arcosh (1+γ/2) := by
  let z := Real.sqrt (γ/2)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hzsq : z^2 = γ/2 := Real.sq_sqrt (by positivity)
  have hzs1 : z^2 ≤ 1 := by rw [hzsq]; linarith
  have hden : 0 < 1-z^2/2 := by linarith
  have hexp : Real.exp (z^2/2) ≤ 1/(1-z^2/2) :=
    Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
  have hfrac : 1/(1-z^2/2) ≤ 1+z^2 := (div_le_iff₀ hden).mpr (by
    nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hzs1)])
  have hc : Real.cosh z ≤ 1+γ/2 := by
    rw [← hzsq]
    exact (Real.cosh_le_exp_half_sq z).trans (hexp.trans hfrac)
  have hl : (1 : ℝ) ≤ 1+γ/2 := by linarith
  have h := Real.cosh_le_cosh.mp (hc.trans_eq (Real.cosh_arcosh hl).symm)
  simpa only [abs_of_nonneg hz0, abs_of_nonneg (Real.arcosh_nonneg hl)] using h

private theorem normalizer_one_le (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    1 ≤ normalizer k (4/(4+γ)) := by
  rw [normalizer, div_div_eq_mul_div]
  apply one_le_eval_T_real
  have hcalc : 2*(4+γ)/4-1 = 1+γ/2 := by ring
  rw [hcalc]
  linarith

private theorem recip_normalizer_exp_le (k : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ ≤ 2) :
    (normalizer k (4/(4+γ)))⁻¹ ≤ 2*Real.exp (-(k : ℝ)*Real.sqrt (γ/2)) := by
  let u := (k : ℝ)*Real.sqrt (γ/2)
  let N := normalizer k (4/(4+γ))
  have hp : 0 < N := zero_lt_one.trans_le (normalizer_one_le k hγ)
  have hle : u ≤ (k : ℝ)*Real.arcosh (1+γ/2) :=
    mul_le_mul_of_nonneg_left (sqrt_half_le_arcosh hγ hγ2) (by positivity)
  have hn : (1/2 : ℝ)*Real.exp u ≤ N := by
    dsimp only [N]
    rw [normalizer_gap_identity k hγ, Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr hle,
      Real.exp_pos (-((k : ℝ)*Real.arcosh (1+γ/2)))]
  rw [neg_mul]
  change N⁻¹ ≤ 2*Real.exp (-u)
  rw [← one_div]
  apply (div_le_iff₀ hp).mpr
  calc
    1 = (2*Real.exp (-u))*((1/2)*Real.exp u) := by
      rw [Real.exp_neg]; field_simp
    _ ≤ (2*Real.exp (-u))*N := mul_le_mul_of_nonneg_left hn (by positivity)

private theorem printed_gap_coefficient_le (q : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    3 * (1/4 - Real.exp (-((q : ℝ)-2)*Real.sqrt (γ/2))) ≤
      1 - (normalizer (q/2) (4/(4+γ)))⁻¹ ^ 2 := by
  let k := q/2
  let z := Real.sqrt (γ/2)
  let N := normalizer k (4/(4+γ))
  let δ := N⁻¹
  let E := Real.exp (-((q : ℝ)-2)*z)
  change 3*(1/4-E) ≤ 1-δ^2
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hN : 1 ≤ N := normalizer_one_le k hγ
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hδ0 : 0 ≤ δ := inv_nonneg.mpr hN0.le
  have hδN : δ*N=1 := inv_mul_cancel₀ hN0.ne'
  have hδ1 : δ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hN hδ0
    simpa only [mul_one, hδN] using h
  have hδsq : δ^2 ≤ 1 := by nlinarith [mul_self_le_mul_self hδ0 hδ1]
  by_cases hγ2 : γ ≤ 2
  · have hd := recip_normalizer_exp_le k hγ hγ2
    change δ ≤ 2*Real.exp (-(k : ℝ)*z) at hd
    have hd' := mul_self_le_mul_self hδ0 hd
    have hexpSq : (2*Real.exp (-(k : ℝ)*z))^2 = 4*Real.exp (-(2*(k : ℝ))*z) := by
      rw [mul_pow, pow_two (Real.exp (-(k : ℝ)*z)), ← Real.exp_add]
      ring_nf
    have hd'' : δ^2 ≤ 4*Real.exp (-(2*(k : ℝ))*z) := by rw [← hexpSq]; simpa only [pow_two] using hd'
    have hq : (q : ℝ) ≤ 2*(k : ℝ)+1 := by
      have hh : q ≤ 2*k+1 := by dsimp [k]; omega
      exact_mod_cast hh
    have he : Real.exp (-(2*(k : ℝ))*z) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hz)
    have ht := hd''.trans (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 4))
    by_cases hev : E ≤ 1/4 <;> linarith
  · by_cases hq2 : 2 ≤ q
    · have hk : (1 : ℝ) ≤ k := by
        have hh : 1 ≤ k := by dsimp [k]; omega
        exact_mod_cast hh
      have hau : (1 : ℝ) ≤ 1+γ/2 := by linarith
      have ha : 0 ≤ Real.arcosh (1+γ/2) := Real.arcosh_nonneg hau
      have hab : 0 ≤ (k : ℝ)*Real.arcosh (1+γ/2) := mul_nonneg (by positivity) ha
      have hc : Real.arcosh (1+γ/2) ≤ (k : ℝ)*Real.arcosh (1+γ/2) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hk) ha]
      have htwo : 2 ≤ N := by
        dsimp only [N]
        rw [normalizer_gap_identity k hγ]
        have hc' : Real.cosh (Real.arcosh (1+γ/2)) ≤
            Real.cosh ((k : ℝ)*Real.arcosh (1+γ/2)) :=
          Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg ha, abs_of_nonneg hab] using hc)
        rw [Real.cosh_arcosh hau] at hc'
        exact (show (2 : ℝ) ≤ 1+γ/2 by linarith).trans hc'
      have hδhalf : δ ≤ 1/2 := by
        have h := mul_le_mul_of_nonneg_left htwo hδ0
        rw [hδN] at h
        linarith
      have hsq := mul_self_le_mul_self hδ0 hδhalf
      have he : 0 < E := Real.exp_pos _
      nlinarith
    · have ht : (q : ℝ) ≤ 1 := by
        exact_mod_cast (show q ≤ 1 by omega)
      have he : 1 ≤ E := Real.one_le_exp (mul_nonneg (by linarith) hz)
      linarith

/-- Anshu–Arad–Vidick, Phys. Rev. B 93, 205142 (2016), Theorem 1:
the explicit printed spectral gap estimate for the original overlapping
windows, of any even width r = 2*q, in the native matrix order. -/
theorem staggered_gap_exponential (q : ℕ) (hq : 0 < q) (Q : ℕ → SpinOp d)
    (hQ : ∀ i, (Q i).PosSemidef) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i) (Q i)) (hiQ : ∀ i, Q i*Q i=Q i)
    (hout : ∀ i, n ≤ i+1 → Q i=0) {γ : ℝ} (hγ : 0 < γ)
    (hgap : γ • (1-chainGround Q hQ hd) ≤ fineHamiltonian Q) :
    (1/4 - Real.exp (-((q : ℝ)-2)*Real.sqrt (γ/2))) • (1-chainGround Q hQ hd) ≤
      staggeredHamiltonian q Q hQ hd := by
  let K : SpinOp d := 1-chainGround Q hQ hd
  let H := staggeredHamiltonian q Q hQ hd
  have hK : 0 ≤ K := (chainGround_projection Q hQ hd).one_sub.nonneg
  have hmain := staggered_gap_amplification q hq Q hQ hd hs hiQ hout hγ hgap
  have ht : (3 : ℝ) • ((1/4 - Real.exp (-((q : ℝ)-2)*Real.sqrt (γ/2))) • K)
      ≤ (3 : ℝ) • H := by
    rw [smul_smul, show (3 : ℝ) • H = (3 : ℕ) • H from Nat.cast_smul_eq_nsmul ℝ 3 H]
    exact (smul_le_smul_of_nonneg_right (printed_gap_coefficient_le q hγ) hK).trans hmain
  exact (smul_le_smul_iff_of_pos_left (by norm_num : (0 : ℝ) < 3)).mp ht

end Detectability.Internal.Construction

namespace Detectability

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
open Detectability.Internal.Ground Detectability.Internal.Construction
open Detectability.Internal.Windows Detectability.Internal.Layers

variable {n : ℕ} {d : Fin n → ℕ}

/-- Extend the genuine finite list of penalties by zero; this is only for
indexing auxiliary words by natural numbers. -/
noncomputable def extendPenalties (Q : Fin (n-1) → SpinOp d) (i : ℕ) : SpinOp d :=
  if hi : i < n-1 then Q ⟨i,hi⟩ else 0

theorem extendPenalties_psd (Q : Fin (n-1) → SpinOp d)
    (hQ : ∀ i, IsStarProjection (Q i)) (i : ℕ) : (extendPenalties Q i).PosSemidef := by
  by_cases hi : i<n-1
  · rw [extendPenalties, dite_eq_left hi]
    exact Matrix.nonneg_iff_posSemidef.mp (hQ ⟨i,hi⟩).nonneg
  · rw [extendPenalties, dite_eq_right hi]
    exact Matrix.PosSemidef.zero

theorem extendPenalties_sum (Q : Fin (n-1) → SpinOp d) :
    fineHamiltonian (extendPenalties Q) = ∑ i, Q i := by
  unfold fineHamiltonian
  rw [← Fin.sum_univ_eq_sum_range (extendPenalties Q)]
  exact Finset.sum_congr rfl fun i _ => dite_eq_left i.isLt

private theorem extendPenalties_supported (Q : Fin (n-1) → SpinOp d)
    (hs : ∀ i, SupportedOn (bondSites n i.val) (Q i)) (i : ℕ) :
    SupportedOn (bondSites n i) (extendPenalties Q i) := by
  by_cases hi : i<n-1
  · rw [extendPenalties, dite_eq_left hi]
    exact hs ⟨i,hi⟩
  · rw [extendPenalties, dite_eq_right hi]
    exact supportedOn_zero _

private theorem extendPenalties_idempotent (Q : Fin (n-1) → SpinOp d)
    (hQ : ∀ i, IsStarProjection (Q i)) (i : ℕ) :
    extendPenalties Q i * extendPenalties Q i = extendPenalties Q i := by
  by_cases hi : i<n-1
  · rw [extendPenalties, dite_eq_left hi]
    exact (hQ ⟨i,hi⟩).isIdempotentElem
  · simp [extendPenalties,hi]

/-- The fine orthogonal kernel projector for a chain with one penalty per physical bond. -/
noncomputable def finiteChainGround (Q : Fin (n-1) → SpinOp d)
    (hQ : ∀ i, IsStarProjection (Q i)) (hd : ∀ x, 0 < d x) : SpinOp d :=
  chainGround (extendPenalties Q) (extendPenalties_psd Q hQ) hd

/-- The constructed ground operator is an orthogonal projection. -/
theorem finiteChainGround_projection (Q : Fin (n-1) → SpinOp d)
    (hQ : ∀ i, IsStarProjection (Q i)) (hd : ∀ x, 0 < d x) :
    IsStarProjection (finiteChainGround Q hQ hd) :=
  chainGround_projection (extendPenalties Q) (extendPenalties_psd Q hQ) hd

/-- The actual Eq. (8) projector penalties for windows of even width
`2*q`, indexed by the two staggered partitions of the open chain. -/
noncomputable def finiteCoarseTerms (q : ℕ) (Q : Fin (n-1) → SpinOp d)
    (hQ : ∀ i, IsStarProjection (Q i)) (hd : ∀ x, 0 < d x) : List (SpinOp d) :=
  (sourceShiftedLayer q (extendPenalties Q) (extendPenalties_psd Q hQ) hd ++
      windowLayer q 0 (extendPenalties Q) (extendPenalties_psd Q hQ) hd).map fun P => 1-P

/-- The coarse Hamiltonian is the sum of those actual local penalties. -/
noncomputable def finiteCoarseHamiltonian (q : ℕ) (Q : Fin (n-1) → SpinOp d)
    (hQ : ∀ i, IsStarProjection (Q i)) (hd : ∀ x, 0 < d x) : SpinOp d :=
  (finiteCoarseTerms q Q hQ hd).sum

private theorem finiteCoarseHamiltonian_eq (q : ℕ) (Q : Fin (n-1) → SpinOp d)
    (hQ : ∀ i, IsStarProjection (Q i)) (hd : ∀ x, 0 < d x) :
    finiteCoarseHamiltonian q Q hQ hd =
      staggeredHamiltonian q (extendPenalties Q) (extendPenalties_psd Q hQ) hd := by
  simp only [finiteCoarseHamiltonian, finiteCoarseTerms, List.map_append, List.sum_append,
    staggeredHamiltonian]

/-- The output is a projector Hamiltonian of genuine locality at most
the prescribed even window width. -/
theorem finiteCoarseTerm_local (q : ℕ) (hq : 0 < q) (Q : Fin (n-1) → SpinOp d)
    (hQ : ∀ i, IsStarProjection (Q i)) (hd : ∀ x, 0 < d x)
    {P : SpinOp d} (hP : P ∈ finiteCoarseTerms q Q hQ hd) :
    IsStarProjection P ∧ ∃ X : Finset (Fin n), X.card ≤ 2*q ∧ SupportedOn X P := by
  let Q' := extendPenalties Q
  let hQ' := extendPenalties_psd Q hQ
  have loc (off b : ℕ) :
      IsStarProjection (1-windowProjector q off b Q' hQ' hd) ∧
        ∃ X : Finset (Fin n), X.card ≤ 2*q ∧ SupportedOn X (1-windowProjector q off b Q' hQ' hd) := by
    let X := windowSites n q off b
    have h1 : SupportedOn X (1 : SpinOp d) := ⟨1, (spinLift_one X).symm⟩
    have hP' : SupportedOn X (windowProjector q off b Q' hQ' hd) :=
      windowProjector_supported q off b Q' hQ' hd
    refine ⟨(windowProjector_projection q off b Q' hQ' hd).one_sub, X,
      window_card_le n q off b hq, ?_⟩
    simpa only [sub_eq_add_neg, neg_smul, one_smul] using
      supportedOn_add h1 (supportedOn_smul hP' (-1))
  obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hP
  rcases List.mem_append.mp hW with hL | hR
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hL
    exact loc q b
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hR
    exact loc 0 b

private theorem finite_fine_sum_ground_iff (Q : Fin (n-1) → SpinOp d)
    (hQ : ∀ i, IsStarProjection (Q i)) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i) (extendPenalties Q i))
    (hi : ∀ i, extendPenalties Q i * extendPenalties Q i = extendPenalties Q i)
    (v : SpinWord d → ℂ) :
    (∑ i, Q i) *ᵥ v = 0 ↔ finiteChainGround Q hQ hd *ᵥ v = v := by
  rw [finiteChainGround, chainGround_fixed_iff _ _ _ hs hi v]
  constructor
  · intro hv i hi'
    have hir : i < n-1 := Finset.mem_range.mp hi'
    let j : Fin (n-1) := ⟨i, hir⟩
    have hsum : (∑ k, (star v ⬝ᵥ (Q k *ᵥ v))) = 0 := by
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, hv, dotProduct_zero]
    have hnonneg (k : Fin (n-1)) (_ : k ∈ (Finset.univ : Finset (Fin (n-1)))) :
        0 ≤ star v ⬝ᵥ (Q k *ᵥ v) :=
      (Matrix.nonneg_iff_posSemidef.mp (hQ k).nonneg).dotProduct_mulVec_nonneg v
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum j (Finset.mem_univ j)
    rw [extendPenalties, dite_eq_left hir]
    exact (Matrix.nonneg_iff_posSemidef.mp (hQ j).nonneg).dotProduct_mulVec_zero_iff.mp hz
  · intro hv
    rw [Matrix.sum_mulVec]
    apply Finset.sum_eq_zero
    intro j _
    simpa only [extendPenalties, dite_eq_left j.isLt] using
      hv j.val (Finset.mem_range.mpr j.isLt)

/-- A vector is fixed by the constructed orthogonal projection precisely
when it lies in the kernel of the original finite Hamiltonian. -/
theorem finiteChainGround_fixed_iff (Q : Fin (n-1) → SpinOp d)
    (hQ : ∀ i, IsStarProjection (Q i)) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i.val) (Q i)) (v : SpinWord d → ℂ) :
    finiteChainGround Q hQ hd *ᵥ v = v ↔ (∑ i, Q i) *ᵥ v = 0 :=
  (finite_fine_sum_ground_iff Q hQ hd (extendPenalties_supported Q hs)
    (extendPenalties_idempotent Q hQ) v).symm

/-- The finite open-chain form of AAV16, Theorem 1 and Eq. (8), with the
same original kernel and the printed exponential gap for every even width.
The input is a matrix-order bound on the orthogonal complement of the
kernel. No nonzero-kernel assumption is needed for this formulation. -/
theorem finite_chain_spectral_gap_amplification (q : ℕ) (hq : 0 < q)
    (Q : Fin (n-1) → SpinOp d)
    (hQ : ∀ i, IsStarProjection (Q i)) (hd : ∀ x, 0 < d x)
    (hs : ∀ i, SupportedOn (bondSites n i.val) (Q i)) {γ : ℝ} (hγ : 0 < γ)
    (hgap : γ • (1-finiteChainGround Q hQ hd) ≤ ∑ i, Q i) :
    ((1/4 - Real.exp (-((q : ℝ)-2)*Real.sqrt (γ/2))) • (1-finiteChainGround Q hQ hd)
      ≤ finiteCoarseHamiltonian q Q hQ hd) ∧
      (∀ v : SpinWord d → ℂ, finiteCoarseHamiltonian q Q hQ hd *ᵥ v = 0 ↔
        (∑ i, Q i) *ᵥ v = 0) := by
  have hs' := extendPenalties_supported Q hs
  have hi' := extendPenalties_idempotent Q hQ
  have hout (i : ℕ) (hi : n ≤ i+1) : extendPenalties Q i=0 :=
    dite_eq_right (by omega)
  have hg : γ • (1-chainGround (extendPenalties Q) (extendPenalties_psd Q hQ) hd) ≤
      fineHamiltonian (extendPenalties Q) := by
    rw [extendPenalties_sum]
    exact hgap
  rw [finiteCoarseHamiltonian_eq]
  exact ⟨staggered_gap_exponential q hq (extendPenalties Q) (extendPenalties_psd Q hQ)
    hd hs' hi' hout hγ hg,
    fun v =>
      (staggered_hamiltonian_same_kernel q hq (extendPenalties Q) (extendPenalties_psd Q hQ)
        hd hs' hi' v).trans (finiteChainGround_fixed_iff Q hQ hd hs v)⟩

end Detectability

end TruthMines.Core.OperatorTheory.ManyBody
