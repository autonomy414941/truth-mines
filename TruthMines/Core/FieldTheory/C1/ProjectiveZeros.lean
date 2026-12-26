/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Common nonzero zeros over an algebraically closed field

A system with fewer equations than variables, all vanishing at
the origin, must have a nonzero common zero. The proof uses the
actual prime-ideal chain of coordinate subspaces, Krull's height
theorem, and the native Nullstellensatz.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace TruthMines.Core.FieldTheory.C1

universe u v w
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι]

/-- Set the first k coordinates of an enumerated polynomial ring
to zero, leaving the rest as actual indeterminates. -/
private def zeroPrefix (K : Type u) [Field K] (ι : Type v) [Fintype ι] (k : ℕ) :
    MvPolynomial ι K →+* MvPolynomial ι K :=
  eval₂Hom C (fun i => if (Fintype.equivFin ι i).val < k then 0 else X i)

private theorem zeroPrefix_comp {k l : ℕ} (h : k ≤ l) :
    (zeroPrefix K ι l).comp (zeroPrefix K ι k) = zeroPrefix K ι l := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [zeroPrefix]
  · intro i
    by_cases hi : (Fintype.equivFin ι i).val < k
    · have hl := lt_of_lt_of_le hi h
      simp [zeroPrefix,hi,hl]
    · simp [zeroPrefix,hi]

private theorem zeroPrefix_ker_lt {k : ℕ} (hk : k < Fintype.card ι) :
    RingHom.ker (zeroPrefix K ι k) < RingHom.ker (zeroPrefix K ι (k+1)) := by
  have hle : RingHom.ker (zeroPrefix K ι k) ≤ RingHom.ker (zeroPrefix K ι (k+1)) := by
    intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    rw [← zeroPrefix_comp (K:=K) (ι:=ι) (Nat.le_succ k),RingHom.comp_apply,hp,map_zero]
  refine lt_of_le_of_ne hle ?_
  intro he
  let i := (Fintype.equivFin ι).symm ⟨k,hk⟩
  have hi : (Fintype.equivFin ι i).val = k := by simp [i]
  have hmem : X i ∈ RingHom.ker (zeroPrefix K ι (k+1)) := by
    simp [RingHom.mem_ker,zeroPrefix,hi]
  rw [← he,RingHom.mem_ker] at hmem
  simp [zeroPrefix,hi] at hmem

/-- The actual kernel of evaluation at the origin has height at
least the number of variables. -/
theorem height_origin_ker_ge :
    (Fintype.card ι : ℕ∞) ≤ (RingHom.ker (eval (0 : ι → K))).height := by
  classical
  let P (k : ℕ) : Ideal (MvPolynomial ι K) := RingHom.ker (zeroPrefix K ι k)
  have hprime (k : ℕ) : (P k).IsPrime := RingHom.ker_isPrime _
  have hfinal : P (Fintype.card ι) = RingHom.ker (eval (0 : ι → K)) := by
    have he : zeroPrefix K ι (Fintype.card ι) =
        (MvPolynomial.C (σ:=ι) (R:=K)).comp (eval (0 : ι → K)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [zeroPrefix]
      · intro i; simp [zeroPrefix]
    ext p
    change zeroPrefix K ι (Fintype.card ι) p = 0 ↔ eval (0 : ι → K) p = 0
    rw [he,RingHom.comp_apply, C_eq_zero]
  rw [← hfinal]
  have h (k : ℕ) (hk : k ≤ Fintype.card ι) : (k : ℕ∞) ≤ (P k).height := by
    induction k with
    | zero => simp
    | succ k ih =>
      let : (P k).IsPrime := hprime k
      let : (P (k+1)).IsPrime := hprime (k+1)
      have hs : P k < P (k+1) := zeroPrefix_ker_lt (Nat.lt_of_succ_le hk)
      have hh := Ideal.height_add_one_le_of_lt_of_isPrime hs
      have ho := ih (Nat.le_of_succ_le hk)
      simpa only [Nat.cast_succ] using (add_le_add ho (le_refl (1:ℕ∞))).trans hh
  exact h _ le_rfl

/-- A system of strictly fewer polynomials than variables, vanishing
at the origin, has a nonzero common zero over an algebraically
closed field. No degree or homogeneity hypothesis is required. -/
theorem exists_nonzero_common_zero [IsAlgClosed K] {J : Type w} [Fintype J]
    (f : J → MvPolynomial ι K) (hcard : Fintype.card J < Fintype.card ι)
    (hzero : ∀ j, eval (0 : ι → K) (f j) = 0) :
    ∃ x : ι → K, x ≠ 0 ∧ ∀ j, eval x (f j) = 0 := by
  classical
  by_contra hnone
  let s := Finset.univ.image f
  let I := Ideal.span (s : Set (MvPolynomial ι K))
  let P := RingHom.ker (eval (0 : ι → K))
  have hz : zeroLocus K I = ({0} : Set (ι → K)) := by
    change zeroLocus K (Ideal.span (s : Set (MvPolynomial ι K))) = _
    rw [zeroLocus_span]
    ext x
    constructor
    · intro hx
      apply Set.mem_singleton_iff.mpr
      by_contra hne
      apply hnone
      refine ⟨x,hne,fun j => ?_⟩
      have hj : f j ∈ (s : Set (MvPolynomial ι K)) :=
        Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩
      simpa only [aeval_eq_eval] using hx (f j) hj
    · rintro (rfl : x = 0)
      intro p hp
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
      simpa only [aeval_eq_eval] using hzero j
  have hrad : I.radical = P := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=K),hz]
    ext p
    simp [P,mem_vanishingIdeal_iff,RingHom.mem_ker,aeval_eq_eval]
  have hprime : P.IsPrime := RingHom.ker_isPrime _
  have hmin : P ∈ I.minimalPrimes := by
    refine ⟨⟨hprime,hrad ▸ Ideal.le_radical⟩,?_⟩
    intro Q hQ _
    rw [← hrad]
    exact hQ.1.radical_le_iff.mpr hQ.2
  have hlo : (Fintype.card ι : ℕ∞) ≤ P.height := height_origin_ker_ge
  have hhi : P.height ≤ s.card := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hs : s.card ≤ Fintype.card J := Finset.card_image_le.trans_eq Finset.card_univ
  exact (not_le_of_gt (ENat.natCast_lt_natCast.mpr hcard))
    (hlo.trans (hhi.trans (ENat.natCast_le_natCast.mpr hs)))

end TruthMines.Core.FieldTheory.C1
