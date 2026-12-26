module

public import TruthMines.Results.SparseMahler.LowFactors
public import TruthMines.Results.SparseMahler.Truncate

/-!
# A short sparse witness with the same nontorsion roots

For a sparse polynomial with many cyclotomic roots, cut through the gap
found by angular analysis. The resulting integer polynomial has the same
noncyclotomic part and its degree is controlled by the size of that part.
Compare E. Dobrowolski (2006), Theorem 2 and Corollaries 1 and 2.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Polynomial Finset
open Core.NumberTheory.MahlerMeasure.SeriesFilter (overC overC_ne_zero)
open scoped Classical

variable {P : ℤ[X]} {k B : ℕ}

lemma free_pos (hm : P.Monic) (h : 1 < (overC P).mahlerMeasure) :
    0 < (freeRoots (overC P)).card := by
  by_contra! hle
  have he := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
  refine h.ne (monic_torsion_mahler (hm.map _) fun z hz ↦ ?_).symm
  by_contra hn
  have hz' : z ∈ freeRoots (overC P) := Multiset.mem_filter.mpr ⟨hz,hn⟩
  rw [he] at hz'
  exact Multiset.notMem_zero z hz'

private lemma cleared_congruence {A Y U V R S : ℂ[X]} {N : ℕ}
    (hu : X^N ∣ R-U) (hv : X^N ∣ S-V) (h : A*R = Y*S) :
    X^N ∣ A*U - Y*V := by
  have hd := dvd_sub (dvd_mul_of_dvd_right hv Y) (dvd_mul_of_dvd_right hu A)
  rw [mul_sub,mul_sub,h,sub_sub_sub_cancel_left] at hd
  exact hd

private lemma recover {A Y U V : ℂ[X]} (hY : Y ≠ 0) (hV : V ≠ 0)
    (hu : U.mahlerMeasure = 1) (hv : V.mahlerMeasure = 1)
    (hU : freeRoots U = 0) (hV' : freeRoots V = 0) (he : A * U = Y * V) :
    A.mahlerMeasure = Y.mahlerMeasure ∧ freeRoots A = freeRoots Y := by
  constructor
  · have h := congrArg mahlerMeasure he
    rwa [mahlerMeasure_mul,mahlerMeasure_mul,hu,hv,mul_one,mul_one] at h
  · have h := congrArg freeRoots he
    have hr := mul_ne_zero hY hV
    have hl : A*U ≠ 0 := by rwa [he]
    rwa [free_mul hl,free_mul hr,hU,hV',add_zero,add_zero] at h

/-- Cut a prefix (possibly the entire polynomial). The quantitative degree
bound involves the number of roots left after removing all roots of unity. -/
theorem short_witness (hm : P.Monic) (h0 : P.coeff 0 ≠ 0) (hk : #P.support ≤ k)
    (h : 1 < (overC P).mahlerMeasure) :
    ∃ T : ℤ[X], #T.support ≤ k ∧ T.coeff 0 = P.coeff 0 ∧
      (overC T).mahlerMeasure = (overC P).mahlerMeasure ∧
      freeRoots (overC T) = freeRoots (overC P) ∧
      T.natDegree ≤ spanFactor k (polygonBudget k) * (freeRoots (overC P)).card := by
  let B := polygonBudget k
  have hg := free_pos hm h
  obtain ⟨s,c,L,hs,hB,he,hgL,hspan,hgap⟩ :=
    binomial_gap hm h0 hk hg (torsion_expansion hm.ne_zero hk)
  have hnB : ∑ n ∈ s, ((-c) n).natAbs ≤ B := by simpa [B] using hB
  obtain ⟨U,_,hu,hmu,hfu,hdu⟩ := low_factors hs hnB hgap
  obtain ⟨V,hV,hv,hmv,hfv,hdv⟩ := low_factors hs hB hgap
  let Y := remainderPoly (overC P)
  let w := (4*B*B + 1)*L
  have hL : 0 < L := hg.trans_le hgL
  have hw : 0 < w := by unfold w; positivity
  have hw' : w = L + B * (4*B*L) := by unfold w; ring
  have hR : ratio k B * L = (k+2)*w := by rw [ratio, mul_assoc]
  have hdeg : (Y * V).natDegree ≤ w := by
    rw [hw']
    apply natDegree_mul_le.trans
    exact Nat.add_le_add (by rw [show Y = _ from rfl, remainder_degree]; exact hgL) hv
  have hcong : X^((k+2)*w) ∣ overC P * U - Y * V := by
    rw [← hR]
    exact cleared_congruence hdu hdv he
  obtain ⟨T,ht,ht0,hT,hte⟩ :=
    truncate h0 hk hw (hu.trans (by rw [hw']; exact Nat.le_add_left _ _)) hdeg hcong
  obtain ⟨htm,htf⟩ := recover (remainder_monic _).ne_zero hV hmu hmv hfu hfv hte
  have hme := congrArg mahlerMeasure he
  rw [mahlerMeasure_mul, mahlerMeasure_mul, binomials_mahler hs,
    binomials_mahler hs, mul_one, mul_one] at hme
  rw [remainder_free] at htf
  exact ⟨T,(card_le_card ht).trans hk,ht0,htm.trans hme.symm,htf,
    hT.trans (hR.ge.trans hspan)⟩

end TruthMines.Results.SparseMahler
