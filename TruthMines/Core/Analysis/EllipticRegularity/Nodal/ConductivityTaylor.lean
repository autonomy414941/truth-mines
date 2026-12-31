/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Nodal.LeadingTaylor
import TruthMines.Core.Geometry.Lorentzian.CoordinatePartialJets
import Mathlib.Tactic.Ring

/-! # Conductivity equation and the first nonzero homogeneous term -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Finset
open scoped Topology ContDiff
namespace TruthMines.Core.Analysis.EllipticRegularity.Nodal

open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Coordinate
variable {n : ℕ}

private theorem word_mul_of_lower_vanish {U : Set (E n)} (hU : IsOpen U)
    {p : E n} (hp : p∈U) (L : List (E n)) {a b : E n → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hvan : ∀ M : List (E n), M.length<L.length →
      iterPartialAlong id M b p = 0) :
    iterPartialAlong id L (fun x => a x * b x) p =
      a p * iterPartialAlong id L b p := by
  induction L generalizing a b with
  | nil => rfl
  | cons i L ih =>
    rw [iterPartialAlong_cons_mul id hU i L ha hb hp]
    have hv (M : List (E n)) (hM : M.length < L.length) :
        iterPartialAlong id M b p = 0 := hvan M (by simpa using hM.trans (Nat.lt_succ_self _))
    have hv' (M : List (E n)) (hM : M.length < L.length) :
        iterPartialAlong id M (partialAlong id i b) p = 0 := by
      have he : partialAlong id i b = iterPartialAlong id [i] b := by
        simp only [iterPartialAlong_cons,iterPartialAlong_nil]
      rw [he,← iterPartialAlong_append]
      exact hvan _ (by simp; omega)
    rw [ih (contDiffOn_partialAlong id hU ha i) hb hv,
      ih ha (contDiffOn_partialAlong id hU hb i) hv',
      hvan L (by simp)]
    simp only [mul_zero,zero_add]
    congr 1
    rw [iterPartialAlong_perm id hU hb (List.perm_append_singleton i L).symm hp,
      iterPartialAlong_append]
    rfl

private theorem homogeneousTaylorTerm_mul {U : Set (E n)} (hU : IsOpen U)
    {p : E n} (hp : p∈U) (k : ℕ) {a b : E n → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hvan : ∀ j<k, iteratedFDeriv ℝ j b p = 0) (v : E n) :
    homogeneousTaylorTerm k (fun x => a x*b x) p v =
      a p * homogeneousTaylorTerm k b p v := by
  let L := List.ofFn (fun _ : Fin k => v)
  have h : ∀ M : List (E n), M.length < L.length →
      iterPartialAlong id M b p = 0 := by
    intro M hM
    rw [iterPartialAlong_eq_iteratedFDeriv id hU hb M hp]
    rw [hvan M.length (by simpa [L] using hM)]
    rfl
  have hcalc := word_mul_of_lower_vanish hU hp L ha hb h
  have he : iteratedFDeriv ℝ k (fun x => a x*b x) p (fun _ => v) =
      a p * iteratedFDeriv ℝ k b p (fun _ => v) := by
    simpa only [L,tupleJet_eq_native hU (ha.mul hb) hp,tupleJet_eq_native hU hb hp] using hcalc
  unfold homogeneousTaylorTerm
  rw [he]
  ring

private theorem partial_smoothOn {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ ∞ u U) (i : Fin n) :
    ContDiffOn ℝ ∞ (partialDeriv i u) U :=
  ((hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)

private theorem partialJet_eq {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ ∞ u U) {p : E n} (hp : p∈U)
    (j : ℕ) (i : Fin n) (v : Fin j → E n) :
    iteratedFDeriv ℝ j (partialDeriv i u) p v =
      iteratedFDeriv ℝ (j+1) u p (Fin.snoc v (stdBasis i)) := by
  have hcd := (hu.contDiffAt (hU.mem_nhds hp)).fderiv_right (m:=∞) (by simp)
  have hl := (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).iteratedFDeriv_comp_left hcd (i:=j) (by simp)
  rw [iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
  have he := congrArg (fun A : (E n) [×j]→L[ℝ] ℝ => A v) hl
  change iteratedFDeriv ℝ j (fun x => fderiv ℝ u x (stdBasis i)) p v = _
  exact he

private theorem partial_jet_zero {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ ∞ u U) {p : E n} (hp : p∈U)
    (j : ℕ) (i : Fin n) (h : iteratedFDeriv ℝ (j+1) u p = 0) :
    iteratedFDeriv ℝ j (partialDeriv i u) p = 0 := by
  ext v
  rw [partialJet_eq hU hu hp j i v,h]
  rfl

private theorem taylorTerm_partial {U : Set (E n)} (hU : IsOpen U)
    {u : E n → ℝ} (hu : ContDiffOn ℝ ∞ u U) {p : E n} (hp : p∈U)
    (k : ℕ) (i : Fin n) :
    partialDeriv i (homogeneousTaylorTerm (k+1) u p) =
      homogeneousTaylorTerm k (partialDeriv i u) p := by
  funext v
  exact homogeneousTaylorTerm_directional hU hu hp k v (stdBasis i)

private theorem taylorTerm_sum {ι : Type*} (s : Finset ι)
    {U : Set (E n)} (hU : IsOpen U) {p : E n} (hp : p∈U)
    (k : ℕ) {f : ι → E n → ℝ} (hf : ∀ i∈s, ContDiffOn ℝ ∞ (f i) U)
    (v : E n) :
    homogeneousTaylorTerm k (fun x => ∑ i∈s, f i x) p v =
      ∑ i∈s, homogeneousTaylorTerm k (f i) p v := by
  unfold homogeneousTaylorTerm
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => ((hf i hi).contDiffAt (hU.mem_nhds hp)).of_le (by simp)),
    _root_.sum_apply,Finset.mul_sum]

private theorem taylorTerm_add {U : Set (E n)} (hU : IsOpen U) {p : E n} (hp : p∈U)
    (k : ℕ) {f g : E n → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (v : E n) :
    homogeneousTaylorTerm k (fun x => f x+g x) p v =
      homogeneousTaylorTerm k f p v + homogeneousTaylorTerm k g p v := by
  unfold homogeneousTaylorTerm
  change (k.factorial:ℝ)⁻¹ * iteratedFDeriv ℝ k (f+g) p (fun _ => v) = _
  rw [iteratedFDeriv_add_apply ((hf.contDiffAt (hU.mem_nhds hp)).of_le (by simp))
    ((hg.contDiffAt (hU.mem_nhds hp)).of_le (by simp))]
  simp [mul_add]

/-- If every centered jet of order less than k+2 is zero, the genuine
homogeneous term of order k+2 of a scalar conductivity solution is harmonic
for the Euclidean Laplacian. -/
theorem conductivity_homogeneousTaylorTerm_harmonic {U : Set (E n)} (hU : IsOpen U)
    {a u : E n → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hu : ContDiffOn ℝ ∞ u U)
    {p : E n} (hp : p∈U) (hpos : 0<a p)
    (hpde : ∀ x∈U, conductivityDiv a u x = 0)
    (k : ℕ) (hvan : ∀ j<k+2, iteratedFDeriv ℝ j u p = 0) :
    Laplacian.laplacian (homogeneousTaylorTerm (k+2) u p) = 0 := by
  have hdp : ∀ i : Fin n, ∀ j<k+1, iteratedFDeriv ℝ j (partialDeriv i u) p = 0 := by
    intro i j hj
    exact partial_jet_zero hU hu hp j i (hvan _ (by omega))
  have hddp : ∀ i : Fin n, ∀ j<k, iteratedFDeriv ℝ j (partialDeriv i (partialDeriv i u)) p = 0 := by
    intro i j hj
    exact partial_jet_zero hU (partial_smoothOn hU hu i) hp j i (hdp i _ (by omega))
  let g (x : E n) := ∑ i : Fin n,
    (partialDeriv i a x * partialDeriv i u x + a x * partialDeriv i (partialDeriv i u) x)
  have hg : g =ᶠ[𝓝 p] 0 := by
    filter_upwards [hU.mem_nhds hp] with x hx
    have he := hpde x hx
    unfold conductivityDiv at he
    change g x = 0
    rw [← he]
    unfold g
    apply Finset.sum_congr rfl
    intro i _
    symm
    exact partialDeriv_mul
      ((ha.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      (((partial_smoothOn hU hu i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
  have hgs : homogeneousTaylorTerm k g p = 0 := by
    funext v
    unfold homogeneousTaylorTerm
    rw [(hg.iteratedFDeriv ℝ k).eq_of_nhds]
    simp
  have hs (v : E n) : a p * ∑ i : Fin n,
      homogeneousTaylorTerm k (partialDeriv i (partialDeriv i u)) p v = 0 := by
    have h := congrFun hgs v
    change homogeneousTaylorTerm k g p v = 0 at h
    unfold g at h
    rw [taylorTerm_sum Finset.univ hU hp k
      (fun i _ => ((partial_smoothOn hU ha i).mul (partial_smoothOn hU hu i)).add
        (ha.mul (partial_smoothOn hU (partial_smoothOn hU hu i) i))) v] at h
    have he (i : Fin n) : homogeneousTaylorTerm k
        (fun x => partialDeriv i a x * partialDeriv i u x +
          a x * partialDeriv i (partialDeriv i u) x) p v =
        a p * homogeneousTaylorTerm k (partialDeriv i (partialDeriv i u)) p v := by
      rw [taylorTerm_add hU hp k
        ((partial_smoothOn hU ha i).mul (partial_smoothOn hU hu i))
        (ha.mul (partial_smoothOn hU (partial_smoothOn hU hu i) i)),
        homogeneousTaylorTerm_mul hU hp k (partial_smoothOn hU ha i)
          (partial_smoothOn hU hu i) (fun j hj => hdp i j (by omega)),
        homogeneousTaylorTerm_mul hU hp k ha (partial_smoothOn hU (partial_smoothOn hU hu i) i) (hddp i)]
      have hz : homogeneousTaylorTerm k (partialDeriv i u) p v = 0 := by
        unfold homogeneousTaylorTerm
        rw [hdp i k (by omega)]
        simp
      rw [hz,mul_zero,zero_add]
    simp_rw [he] at h
    rwa [← Finset.mul_sum] at h
  have hsum (v : E n) : ∑ i : Fin n,
      partialDeriv i (partialDeriv i (homogeneousTaylorTerm (k+2) u p)) v = 0 := by
    have h := (mul_eq_zero.mp (hs v)).resolve_left hpos.ne'
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [taylorTerm_partial hU hu hp (k+1) i,
      taylorTerm_partial hU (partial_smoothOn hU hu i) hp k i]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  funext v
  change (∑ i : Fin n, iteratedFDeriv ℝ 2 (homogeneousTaylorTerm (k+2) u p) v
    ![(EuclideanSpace.basisFun (Fin n) ℝ) i,(EuclideanSpace.basisFun (Fin n) ℝ) i]) = 0
  convert hsum v using 1
  apply Finset.sum_congr rfl
  intro i _
  have hsm := (homogeneousTaylorTerm_smooth (k+2) u p).contDiffOn (s:=univ)
  have he := partialJet_eq isOpen_univ hsm (mem_univ v) 1 i (fun _ => stdBasis i)
  rw [iteratedFDeriv_one_apply] at he
  change partialDeriv i (partialDeriv i (homogeneousTaylorTerm (k+2) u p)) v = _ at he
  rw [he]
  congr 1
  funext j
  fin_cases j
  · simp [stdBasis,EuclideanSpace.basisFun_apply]
  · change (EuclideanSpace.basisFun (Fin n) ℝ) i = Fin.snoc (α:=fun _ => E n) (fun _ : Fin 1 => stdBasis i) (stdBasis i) (Fin.last 1)
    rw [Fin.snoc_last]
    simp [stdBasis,EuclideanSpace.basisFun_apply]

end TruthMines.Core.Analysis.EllipticRegularity.Nodal
end
