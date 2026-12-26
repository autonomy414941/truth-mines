module

public import TruthMines.Core.Combinatorics.UniformIntegerCoupling.Invariant

/-! A coefficient slice and its commutator with the total derivative. -/

@[expose] public section


open Finset Module MvPolynomial

namespace TruthMines.Core.Combinatorics.UniformIntegerCoupling
noncomputable section

variable {I : Type}

def part (i : I) (q : ℕ) (P : Poly I) : Poly I :=
  .ofCoeff (P.coeff.filter fun e => e i = q)

theorem part_coeff (i : I) (q : ℕ) (P : Poly I) (e : I →₀ ℕ) :
    (part i q P).coeff e = if e i = q then P.coeff e else 0 :=
  Finsupp.filter_apply _ _ _

private theorem part_sum {J : Type} (i : I) (q : ℕ) (s : Finset J) (P : J → Poly I) :
    part i q (∑ j ∈ s, P j) = ∑ j ∈ s, part i q (P j) := by
  ext e
  simp [part_coeff,sum_ite_irrel]

private theorem apart (P : Poly I) (i j : I) (q : ℕ) (hne : j ≠ i) :
    pderiv j (part i q P) = part i q (pderiv j P) := by
  ext e
  simp [coeff_pderiv,part_coeff,Ne.symm hne,ite_mul]

private theorem step (P : Poly I) (i : I) (q : ℕ) :
    pderiv i (part i q P * X i) = (q+1 : ℕ) • part i q P := by
  ext e
  rw [coeff_pderiv,coeff_mul_X,coeff_smul,nsmul_eq_mul]
  simp only [part_coeff]
  by_cases he : e i = q <;> simp [he,mul_comm]

private theorem shift (P : Poly I) (i : I) (q : ℕ) :
    part i q (pderiv i P) * X i = (q+1 : ℕ) • part i (q+1) P := by
  classical
  ext e
  rw [coeff_mul_X',coeff_smul,part_coeff,nsmul_eq_mul]
  by_cases he : e i = 0
  · simp [he,part_coeff]
  · rw [ite_eq_left (Finsupp.mem_support_iff.mpr he),part_coeff,coeff_pderiv,
      Finsupp.sub_add_single_one_cancel he,Finsupp.tsub_apply,Finsupp.single_eq_same]
    by_cases h : e i = q+1
    · simp [h,mul_comm]
    · simp [h,show e i - 1 ≠ q by omega]

variable [Fintype I]

private theorem total_step (P : Poly I) (i : I) (q : ℕ) (hp : ∑ j, pderiv j P = 0) :
    ∑ j, pderiv j (part i q P * X i) =
      (q+1 : ℕ) • (part i q P - part i (q+1) P) := by
  classical
  let R := (q+1 : ℕ) • (part i q P - part i (q+1) P)
  have he (j) : pderiv j (part i q P * X i) =
      part i q (pderiv j P) * X i + if j = i then R else 0 := by
    by_cases hj : j = i
    · subst j
      rw [step,shift,ite_eq_left rfl]
      simp only [R,smul_sub]
      abel
    · rw [pderiv_mul,apart P i j q hj,pderiv_X_of_ne (Ne.symm hj),ite_eq_right hj]
      simp
  have hz : part i q (0 : Poly I) = 0 := by ext; simp [part_coeff]
  simp only [he,sum_add_distrib,← sum_mul,← part_sum,hp,hz,zero_mul,zero_add]
  simp [R]

private theorem annihilate {h : I → ℕ} {D : ℕ} {P : Poly I} (hp : Balanced D h P)
    (Q : Poly I) (hq : Inside h Q) : pairing h P (∑ j, pderiv j Q) = 0 := by
  have he (j) : pairing h P (pderiv j Q) = pairing h Q (raiseOp h j P) := by
    rw [pair_comm,adjoint _ _ _ _ hq]
  rw [pair_sum]
  simp only [he,← pair_sum,hp.upper]
  simp [pairing]

omit [Fintype I] in
private theorem inside_part {h : I → ℕ} {P : Poly I} (hp : Inside h P)
    (i : I) (q : ℕ) (hq : q < h i) : Inside h (part i q P * X i) := by
  classical
  intro e he j
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  rw [support_X,mem_singleton] at hb
  subst b
  rw [mem_support_iff,part_coeff] at ha
  by_cases hi : a i = q
  · rw [ite_eq_left hi] at ha
    by_cases hj : j = i
    · subst j
      simp [hi,hq]
    · simpa [hj] using hp _ (mem_support_iff.mpr ha) j
  · simp [hi] at ha

theorem equal_parts {h : I → ℕ} {D : ℕ} {P : Poly I} (hp : Balanced D h P)
    (i : I) (q : ℕ) (hq : q ≤ h i) :
    pairing h P (part i q P) = pairing h P (part i 0 P) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have hz := annihilate hp (part i q P * X i) (inside_part hp.inside i q hq)
    rw [total_step P i q hp.lower] at hz
    have he (Q R : Poly I) : pairing h P ((q+1 : ℕ) • (Q-R)) =
        ((q : ℝ)+1) * (pairing h P Q - pairing h P R) := by
      rw [pairing,pairing,pairing,← sum_sub_distrib,mul_sum]
      apply sum_congr rfl
      intro e _
      rw [coeff_smul,coeff_sub,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring
    rw [he] at hz
    have hn : (q : ℝ) + 1 ≠ 0 := by positivity
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)).symm.trans (ih (by omega))

end
end TruthMines.Core.Combinatorics.UniformIntegerCoupling
