-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.ArthurStratificationInversion.BoundaryQuadratic
import Mathlib.Tactic

/-! The noncyclic rank-four ideal fibers at a squared prime modulus. -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ArthurStratificationInversion

open Polynomial
open scoped BigOperators Classical Polynomial

/-- The true quadratic root relation, with nonzero constant. -/
def offPlaneRelation {q : ℕ} (s : ZMod q) (t : (ZMod q)ˣ) : (ZMod q)[X] :=
  X ^ 2 - (C s * X - C (t : ZMod q))

private theorem offPlane_lower_degree {q : ℕ} (s : ZMod q) (t : (ZMod q)ˣ) :
    (C s * X - C (t : ZMod q) : (ZMod q)[X]).degree < 2 := by
  exact (degree_sub_le _ _).trans_lt (max_lt
    ((degree_C_mul_X_le s).trans_lt (by norm_num))
    ((degree_C_le (a := (t : ZMod q))).trans_lt (by norm_num)))

theorem offPlaneRelation_monic {q : ℕ} [NeZero q] (s : ZMod q) (t : (ZMod q)ˣ) :
    (offPlaneRelation s t).Monic :=
  monic_X_pow_sub (offPlane_lower_degree s t)

theorem offPlaneRelation_natDegree {q : ℕ} [Fact (1 < q)]
    (s : ZMod q) (t : (ZMod q)ˣ) : (offPlaneRelation s t).natDegree = 2 := by
  apply natDegree_eq_of_degree_eq_some
  unfold offPlaneRelation
  rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact offPlane_lower_degree s t),
    degree_X_pow]

theorem offPlaneRoot_relation {q : ℕ} (s : ZMod q) (t : (ZMod q)ˣ) :
    let P := offPlaneRelation s t
    AdjoinRoot.root P ^ 2 = AdjoinRoot.of P s * AdjoinRoot.root P - AdjoinRoot.of P t := by
  let P := offPlaneRelation s t
  have h := AdjoinRoot.eval₂_root P
  change (X^2 - (C s * X - C (t : ZMod q))).eval₂
    (AdjoinRoot.of P) (AdjoinRoot.root P) = 0 at h
  apply sub_eq_zero.mp
  simpa [eval₂_sub, eval₂_mul, eval₂_pow] using h

theorem offPlaneRoot_isUnit {q : ℕ} (s : ZMod q) (t : (ZMod q)ˣ) :
    IsUnit (AdjoinRoot.root (offPlaneRelation s t)) := by
  let P := offPlaneRelation s t
  let x := AdjoinRoot.root P
  let y := (AdjoinRoot.of P s - x) * AdjoinRoot.of P (↑t⁻¹ : ZMod q)
  have hxy : x * y = 1 := by
    have h : x^2 = AdjoinRoot.of P s*x - AdjoinRoot.of P (t : ZMod q) :=
      offPlaneRoot_relation s t
    dsimp [y]
    rw [← mul_assoc, show x * (AdjoinRoot.of P s - x) = AdjoinRoot.of P (t : ZMod q) by
      linear_combination -h, ← map_mul, Units.mul_inv, map_one]
  exact ⟨⟨x,y,hxy,(mul_comm _ _).trans hxy⟩,rfl⟩

/-- The frequency vector of the off-plane inversion on the full squared grid. -/
def offPlaneFrequency (q : ℕ) (η₁ η₂ η₃ : ℤ) : Fin 3 → ℤ :=
  ![(q:ℤ)*η₁, (q:ℤ)*η₂, (q:ℤ)*η₃]

/-- The corresponding unnormalized individual ideal-fiber Fourier contribution. -/
def offPlaneFiber (q : ℕ) [NeZero (q*q)] (η₁ η₂ η₃ c : ℤ) (J : Ideal ℤ[X]) : ℂ :=
  ∑ β : Fin 3 → ZMod (q*q),
    if steinbergCharPoly 4 (zmodLiftVec 4 (q*q) β) c ∈ J then
      ZMod.stdAddChar (-frequencyPairing (N := 4) (offPlaneFrequency q η₁ η₂ η₃) β) else 0

/-- The quadratic contribution is either zero or the exact residue-field phase. -/
theorem offPlaneQuadratic_eval (q : ℕ) [Fact q.Prime] [Fact (1 < q)] [NeZero (q*q)]
    (η₁ η₂ η₃ c : ℤ) (s : ZMod q) (t : (ZMod q)ˣ) :
    offPlaneFiber q η₁ η₂ η₃ c (modMonicIdeal q (offPlaneRelation s t)) =
      if s * (η₂ : ZMod q) + (t : ZMod q) * (η₃ : ZMod q) = -(η₁ : ZMod q) then
        (q : ℂ)^4 * ZMod.stdAddChar
          (-s*(η₁ : ZMod q) - (t : ZMod q)*(η₂ : ZMod q) +
            (c : ZMod q)*(-s*(η₃ : ZMod q)-(η₂ : ZMod q))*(↑t⁻¹ : ZMod q))
      else 0 := by
  classical
  let P := offPlaneRelation s t
  let J := modMonicIdeal q P
  let E := modMonicEquiv q P
  let x := AdjoinRoot.root P
  have hP : P.Monic := offPlaneRelation_monic s t
  have hdeg : P.natDegree = 2 := offPlaneRelation_natDegree s t
  have hO := modMonic_char_annihilation q P
  have hM : ((q*q : ℕ) : ℤ[X] ⧸ J) = 0 := by rw [Nat.cast_mul,hO,zero_mul]
  let f := quotientCoeffMap 4 (q*q) J hM
  let ξ := offPlaneFrequency q η₁ η₂ η₃
  let g := frequencyPairing (N := 4) (M := q*q) ξ
  have hfs : Function.Surjective f :=
    modMonic_quotientCoeffMap_surjective 4 _ q P hP (offPlaneRoot_isUnit s t)
      (by rw [hdeg]; norm_num) hM
  let m₀ : ZMod q := (-s*(η₃ : ZMod q)-(η₂ : ZMod q))*(↑t⁻¹ : ZMod q)
  let mom : Fin P.natDegree → ZMod q := fun i => if i.1=0 then m₀ else -(η₃ : ZMod q)
  let L := rootLinearMoment q P hP mom
  have hL₀ : L 1 = m₀ := by
    have h0 := rootLinearMoment_pow q P hP mom ⟨0, by omega⟩
    simpa [mom,L,pow_zero] using h0
  have hL₁ : L x = -(η₃ : ZMod q) := by
    have h1 := rootLinearMoment_pow q P hP mom ⟨1, by omega⟩
    simpa [mom,L,x] using h1
  have hrel : x^2 = AdjoinRoot.of P s*x - AdjoinRoot.of P (t : ZMod q) :=
    offPlaneRoot_relation s t
  have hLs (v : ZMod q) (z : AdjoinRoot P) :
      L (AdjoinRoot.of P v*z)=v*L z := rootLinearMoment_mul_scalar q P hP mom v z
  have hL₂ : L (x^2) = (η₂ : ZMod q) := by
    rw [hrel,map_sub,hLs,hL₁,← mul_one (AdjoinRoot.of P (t : ZMod q)),hLs,hL₀]
    dsimp [m₀]
    calc
      _ = -s*(η₃ : ZMod q) - (-s*(η₃ : ZMod q)-(η₂ : ZMod q)) *
          ((t : ZMod q)*(↑t⁻¹ : ZMod q)) := by ring
      _ = _ := by rw [Units.mul_inv,mul_one]; ring
  have hx₃ : x^3 = AdjoinRoot.of P s*x^2 - AdjoinRoot.of P (t : ZMod q)*x := by
    linear_combination x*hrel
  have hL₃ : L (x^3) = s*(η₂ : ZMod q)+(t : ZMod q)*(η₃ : ZMod q) := by
    rw [hx₃,map_sub,hLs,hLs,hL₂,hL₁]; ring
  have hx₄ : x^4 = AdjoinRoot.of P s*x^3 - AdjoinRoot.of P (t : ZMod q)*x^2 := by
    linear_combination x^2*hrel
  have hLc : L (c : AdjoinRoot P) = (c : ZMod q)*m₀ := by
    rw [show (c : AdjoinRoot P) = AdjoinRoot.of P (c : ZMod q)*1 by simp,
      hLs,hL₀]
  let ell := (inflateResidue q q).comp (L.toAddMonoidHom.comp E.toAddEquiv.toAddMonoidHom)
  have hcolumn (i : Fin 3) :
      ell (f (signedColumn 4 (q*q) i)) =
        inflateResidue q q (L (x^(4-1-i.1))) := by
    change inflateResidue q q (L (E (f (signedColumn 4 (q*q) i)))) = _
    rw [show f (signedColumn 4 (q*q) i) =
        (Ideal.Quotient.mk J X)^(4-1-i.1) from quotientCoeffMap_signedColumn 4 _ J hM i,
      map_pow,show E (Ideal.Quotient.mk J X) = x from modMonicEquiv_root q P]
  have hcolg (i : Fin 3) :
      g (signedColumn 4 (q*q) i) =
        inflateResidue q q (((-1 : ZMod q)^(i.1+1)) * (![η₁,η₂,η₃] i : ZMod q)) := by
    rw [show g = frequencyPairing (N := 4) ξ from rfl,frequencyPairing_signedColumn]
    fin_cases i <;> norm_num [ξ,offPlaneFrequency,inflateResidue_intCast]
  by_cases hs : s*(η₂ : ZMod q)+(t : ZMod q)*(η₃ : ZMod q) = -(η₁ : ZMod q)
  · rw [ite_eq_left hs]
    have hfg : ell.comp f = g := by
      apply signedColumns_hom_ext
      intro i
      change ell (f (signedColumn 4 (q*q) i)) = g (signedColumn 4 (q*q) i)
      rw [hcolumn,hcolg]
      fin_cases i <;> norm_num [hL₁,hL₂,hL₃,hs]
    have hJ : Nat.card (ℤ[X] ⧸ J) = q^2 := by rw [card_modMonicIdeal q P hP,hdeg]
    have hcKer : Nat.card f.ker = q^4 := by
      have hc := AddSubgroup.card_ker_mul_card_of_surjective hfs
      rw [hJ,Nat.card_fun] at hc
      simp only [Nat.card_fin,Nat.card_zmod] at hc
      apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out (p := q.Prime)).pos 2)
      rw [hc]; ring
    let y := -((Ideal.Quotient.mk J X)^4+(-1 : ℤ[X] ⧸ J)^4*(c : ℤ[X] ⧸ J))
    change (∑ β : Fin 3 → ZMod (q*q), if steinbergCharPoly 4
      (zmodLiftVec 4 (q*q) β) c ∈ J then ZMod.stdAddChar (-g β) else 0) = _
    simp_rw [steinberg_mem_iff_coeffFiber 4 (q*q) J hM c]
    rw [← hfg]
    change (∑ β : Fin 3 → ZMod (q*q), if f β=y then ZMod.stdAddChar
      ((-ell) (f β)) else 0) = _
    rw [finiteFiberSum_eq f (-ell) hfs y,hcKer,Nat.cast_pow]
    congr 1
    change ZMod.stdAddChar (-ell y) = _
    have hEval : L (E (-y)) = -s*(η₁ : ZMod q) - (t : ZMod q)*(η₂ : ZMod q) +
          (c : ZMod q)*m₀ := by
      rw [show -y = (Ideal.Quotient.mk J X)^4+(-1 : ℤ[X] ⧸ J)^4*(c : ℤ[X] ⧸ J)
        by simp [y]]
      norm_num
      rw [show E (Ideal.Quotient.mk J X) = x from modMonicEquiv_root q P,
        hx₄,map_sub,hLs,hLs,hL₃,hs,hL₂,hLc]; ring
    have hphase : -ell y = inflateResidue q q (L (E (-y))) := by
      change -(inflateResidue q q (L (E y))) = _
      simp
    rw [hphase,inflateResidue_stdChar,hEval]
    dsimp [m₀]
    ring_nf
  · rw [ite_eq_right hs]
    by_contra hnon
    have hk := ker_le_of_nonzero_idealFiber 4 (q*q) c ξ J hM hnon
    let ell' := totalFiberFunctional f g hfs hk
    have hmatch (i : Fin 2) :
        ell ((Ideal.Quotient.mk J X)^(i.1+1)) = ell' ((Ideal.Quotient.mk J X)^(i.1+1)) := by
      let j : Fin 3 := ⟨2-i.1,by omega⟩
      have hj : 4-1-j.1=i.1+1 := by simp [j]; omega
      rw [← hj, ← quotientCoeffMap_signedColumn 4 (q*q) J hM j]
      rw [show ell' (f (signedColumn 4 (q*q) j)) = g (signedColumn 4 (q*q) j)
        from totalFiberFunctional_apply f g hfs hk _,hcolumn,hcolg]
      fin_cases i <;> norm_num [j,hL₁,hL₂]
    have heq : ell = ell' := by
      ext v
      have hd := modMonic_digitCombination_surjective q P hP (offPlaneRoot_isUnit s t)
      obtain ⟨z,hz⟩ := hd v
      rw [← hz]
      simp only [digitCombination,integerCombination_apply,map_sum,map_zsmul]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact hmatch (Fin.cast hdeg i)
    have h0 := totalFiberFunctional_apply f g hfs hk (signedColumn 4 (q*q) 0)
    change ell' (f (signedColumn 4 (q*q) 0))=g (signedColumn 4 (q*q) 0) at h0
    rw [← heq,hcolumn,hcolg] at h0
    apply hs
    have h0' := (inflateResidue_injective q q) h0
    norm_num [hL₃] at h0' ⊢
    exact h0'

end TruthMines.Results.ArthurStratificationInversion
