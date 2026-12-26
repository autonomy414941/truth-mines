module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.UnramifiedHecke
import Mathlib.Tactic.Ring

/-!
# Ramified prime Hecke operators on integral weight-two symbols

At a prime dividing the level, the classical operator `U_p` is the sum of
the upper prime matrices only. The right refactorization, with correcting
factors in the genuine integral level subgroup, descends this operator to
the existing weight-two coinvariants without inverting any integer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped BigOperators MatrixGroups

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.HeckeMatrix

private theorem gamma0_dvd_entry {N : ℕ} (g : Gamma0 N) : (N : ℤ) ∣ g.val 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property)

private theorem gamma0_mem_of_dvd {N : ℕ} {g : SL(2,ℤ)} (h : (N : ℤ) ∣ g 1 0) :
    g ∈ Gamma0 N :=
  Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)

/-- The upper prime representatives are permuted on the right by a level
matrix at a prime dividing the level. The correcting factors lie in `Gamma0 M`. -/
theorem ramifiedUpper_perm (M p : ℕ) [Fact p.Prime] (hpM : p ∣ M) (g : Gamma0 M) :
    ∃ σ : Equiv.Perm (ZMod p), ∀ u, ∃ v : Gamma0 M,
      heckeU p u.val * (g.val : Mat2) =
        (v.val : Mat2) * heckeU p (σ u).val := by
  let a : ℤ := g.val 0 0
  let b : ℤ := g.val 0 1
  let c : ℤ := g.val 1 0
  let d : ℤ := g.val 1 1
  have hcM : (M : ℤ) ∣ c := gamma0_dvd_entry g
  have hcp : (c : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ((Int.natCast_dvd_natCast.mpr hpM).trans hcM)
  have hdet : a * d - b * c = 1 := by
    change (g.val : Mat2) 0 0 * (g.val : Mat2) 1 1 - (g.val : Mat2) 0 1 * (g.val : Mat2) 1 0 = _
    rw [← det_fin_two, det_coe]
  have hdmod : (a : ZMod p) * (d : ZMod p) = 1 := by
    have h := congrArg (fun m : ℤ ↦ (m : ZMod p)) hdet
    simpa only [Int.cast_sub, Int.cast_mul, hcp, mul_zero, sub_zero, Int.cast_one] using h
  have hne : (a : ZMod p) * (d : ZMod p) ≠ 0 := by rw [hdmod]; exact one_ne_zero
  have had := mul_ne_zero_iff.mp hne
  let F (x : ZMod p) := ((b : ZMod p) + x * (d : ZMod p)) * (a : ZMod p)⁻¹
  have hF : Function.Injective F := by
    intro x y h
    change (((b : ZMod p) + x * (d : ZMod p)) * (a : ZMod p)⁻¹) =
      (((b : ZMod p) + y * (d : ZMod p)) * (a : ZMod p)⁻¹) at h
    exact mul_right_cancel₀ had.2 (add_left_cancel (mul_right_cancel₀ (inv_ne_zero had.1) h))
  let σ : Equiv.Perm (ZMod p) := Equiv.ofBijective F ⟨hF, Finite.injective_iff_surjective.mp hF⟩
  refine ⟨σ, fun u ↦ ?_⟩
  let v := σ u
  let A : ℤ := a + (u.val : ℤ) * c
  let B : ℤ := b + (u.val : ℤ) * d
  have hpdiv : (p : ℤ) ∣ B - A * (v.val : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hv : v = F u := rfl
    simp only [B, A, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      hcp, mul_zero, add_zero, hv, F]
    rw [mul_comm (a : ZMod p), mul_assoc, inv_mul_cancel₀ had.1, mul_one, sub_self]
  let C : Mat2 := !![A, (B - A * (v.val : ℤ)) / (p : ℤ); (p : ℤ) * c, d - c * (v.val : ℤ)]
  have he : (B - A * (v.val : ℤ)) / (p : ℤ) * (p : ℤ) = B - A * (v.val : ℤ) :=
    Int.ediv_mul_cancel hpdiv
  have hfactor : heckeU p u.val * (g.val : Mat2) = C * heckeU p v.val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [C, heckeU, Matrix.mul_apply, Fin.sum_univ_two]
    · change 1 * a + (u.val : ℤ) * c = A * 1 + ((B - A * (v.val : ℤ)) / (p : ℤ)) * 0
      simp [A]
    · change 1 * b + (u.val : ℤ) * d = A * (v.val : ℤ) + ((B - A * (v.val : ℤ)) / (p : ℤ)) * (p : ℤ)
      rw [one_mul, he]
      change B = A * (v.val : ℤ) + (B - A * (v.val : ℤ))
      ring
    · change 0 * a + (p : ℤ) * c = ((p : ℤ) * c) * 1 + (d - c * (v.val : ℤ)) * 0
      simp
    · change 0 * b + (p : ℤ) * d = ((p : ℤ) * c) * (v.val : ℤ) + (d - c * (v.val : ℤ)) * (p : ℤ)
      ring
  have hdetC : C.det = 1 := by
    have h := congrArg Matrix.det hfactor
    rw [det_mul, det_mul, heckeU_det, heckeU_det, det_coe, mul_one] at h
    exact mul_right_cancel₀ (prime_cast_ne_zero p) (by simpa only [one_mul] using h.symm)
  let z : SL(2,ℤ) := ⟨C, hdetC⟩
  have hz : z ∈ Gamma0 M := gamma0_mem_of_dvd (show (M : ℤ) ∣ (p : ℤ) * c from dvd_mul_of_dvd_right hcM _)
  exact ⟨⟨z, hz⟩, hfactor⟩

/-- The rational `GL₂(ℚ)` form of the right permutation of upper prime
representatives modulo `Gamma0 M` when `p ∣ M`. -/
theorem ramifiedUpper_right_perm (M p : ℕ) [Fact p.Prime] (hpM : p ∣ M) (a : Gamma0 M) :
    ∃ σ : Equiv.Perm (ZMod p), ∀ u, ∃ z : Gamma0 M,
      primeHeckeMatrix p (some u) * mapGL ℚ a.val =
        mapGL ℚ z.val * primeHeckeMatrix p (some (σ u)) := by
  obtain ⟨σ, hσ⟩ := ramifiedUpper_perm M p hpM a
  refine ⟨σ, fun u ↦ ?_⟩
  obtain ⟨z, hz⟩ := hσ u
  refine ⟨z, ?_⟩
  simp only [primeHeckeMatrix_some]
  exact ratGL_mul_refactor _ _ _ _ a.val z.val hz

/-- Distinct upper prime representatives are distinct even modulo left
multiplication by the full integral special linear group. -/
theorem ramifiedUpper_index_unique (p : ℕ) [Fact p.Prime] {u v : ZMod p} (g : SL(2,ℤ))
    (he : (g : Mat2) * heckeU p u.val = heckeU p v.val) : u = v := by
  have h00 : (g : Mat2) 0 0 = 1 := by
    simpa [heckeU, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun A : Mat2 ↦ A 0 0) he
  have h01 : (u.val : ℤ) + (g : Mat2) 0 1 * p = (v.val : ℤ) := by
    simpa [heckeU, Matrix.mul_apply, Fin.sum_univ_two, h00] using
      congrArg (fun A : Mat2 ↦ A 0 1) he
  have hp0 : (p : ZMod p) = 0 := by simp
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hp0, mul_zero, add_zero]
    using congrArg (fun x : ℤ ↦ (x : ZMod p)) h01

/-- Every upper prime representative is a right level translate of the
diagonal representative, without any condition on the residue digit. -/
theorem ramifiedUpper_rightTranslate (N p : ℕ) [Fact p.Prime] (u : ZMod p) :
    ∃ g : Gamma0 N, heckeU p 0 * (g.val : Mat2) = heckeU p u.val := by
  let z : SL(2,ℤ) := ⟨translationMatrix (u.val : ℤ), by
    simp [translationMatrix, Matrix.det_fin_two]⟩
  have hz : z ∈ Gamma0 N := by
    apply gamma0_mem_of_dvd
    simp [z, translationMatrix]
  refine ⟨⟨z, hz⟩, ?_⟩
  change heckeU p 0 * translationMatrix (u.val : ℤ) = heckeU p u.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heckeU, translationMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The upper prime representatives exhaust the left classes in the
ramified double coset. Each occurs as a right translate of the diagonal
with entries `(1, p)`, and the normal form for such a translate is unique. -/
theorem ramifiedUpper_representative_existsUnique (N p : ℕ) [Fact p.Prime]
    (hpN : p ∣ N) (g : Gamma0 N) :
    ∃! u : ZMod p, ∃ a : Gamma0 N,
      heckeU p 0 * (g.val : Mat2) = (a.val : Mat2) * heckeU p u.val := by
  obtain ⟨σ, hσ⟩ := ramifiedUpper_perm N p hpN g
  obtain ⟨a, ha⟩ := hσ 0
  have ha' : heckeU p 0 * (g.val : Mat2) = (a.val : Mat2) * heckeU p (σ 0).val := by
    simpa using ha
  refine ⟨σ 0, ⟨a, ha'⟩, ?_⟩
  rintro b ⟨c, hc⟩
  have hh := hc.symm.trans ha'
  have he : ((a.val⁻¹ * c.val : SL(2,ℤ)) : Mat2) * heckeU p b.val =
      heckeU p (σ 0).val := by
    rw [Matrix.SpecialLinearGroup.coe_mul, mul_assoc, hh, ← mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul]
  exact ramifiedUpper_index_unique p _ he

private def ramifiedUpperTrace (p : ℕ) [Fact p.Prime] : Module.End ℤ CuspDegreeZero :=
  ∑ u : ZMod p, upperAct p u

private theorem ramifiedUpperTrace_comp_integral (N p : ℕ) [Fact p.Prime] (hpN : p ∣ N)
    (a : Gamma0Projective N) :
    (cuspQ N ∘ₗ ramifiedUpperTrace p) ∘ₗ cuspDegreeZeroRep (Gamma0Projective N) a =
      cuspQ N ∘ₗ ramifiedUpperTrace p := by
  obtain ⟨z, hz, hza⟩ := Subgroup.mem_map.mp a.property
  obtain ⟨σ, hσ⟩ := ramifiedUpper_perm N p hpN ⟨z, hz⟩
  have h (i : ZMod p) (x : CuspDegreeZero) :
      cuspQ N (upperAct p i (cuspDegreeZeroRep (Gamma0Projective N) a x)) =
        cuspQ N (upperAct p (σ i) x) := by
    obtain ⟨g, hfact⟩ := hσ i
    let a' : Gamma0Projective N :=
      ⟨projectiveModularQuotient g.val, ⟨g.val, g.property, rfl⟩⟩
    have hm : upperAct p i * cuspDegreeZeroRep (Gamma0Projective N) a =
        cuspDegreeZeroRep (Gamma0Projective N) a' * upperAct p (σ i) := by
      unfold upperAct
      rw [← matrixAct_integral _ a z hza, ← matrixAct_integral _ a' g.val rfl,
        ← matrixAct_mul, ← matrixAct_mul]
      exact matrixAct_eq _ _ hfact
    have hx := LinearMap.congr_fun hm x
    change upperAct p i (cuspDegreeZeroRep (Gamma0Projective N) a x) =
      cuspDegreeZeroRep (Gamma0Projective N) a' (upperAct p (σ i) x) at hx
    rw [hx]
    exact Representation.Coinvariants.mk_self_apply _ _ _
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, ramifiedUpperTrace, LinearMap.sum_apply, map_sum]
  calc
    _ = ∑ i, cuspQ N (upperAct p (σ i) x) := Finset.sum_congr rfl fun i _ ↦ h i x
    _ = _ := Equiv.sum_comp σ (fun i ↦ cuspQ N (upperAct p i x))

/-- The genuine ramified prime operator `U_p` on integral weight-two modular symbols. -/
@[no_expose] def weightTwoUp (N p : ℕ) [Fact p.Prime] (hpN : p ∣ N) :
    Module.End ℤ (WeightTwoSymbols (Gamma0Projective N)) :=
  Representation.Coinvariants.lift (cuspDegreeZeroRep (Gamma0Projective N))
    (cuspQ N ∘ₗ ramifiedUpperTrace p) (ramifiedUpperTrace_comp_integral N p hpN)

theorem weightTwoUp_apply_mk (N p : ℕ) [Fact p.Prime] (hpN : p ∣ N) (x : CuspDegreeZero) :
    weightTwoUp N p hpN (cuspQ N x) = ∑ u : ZMod p, cuspQ N (upperAct p u x) := by
  have h : weightTwoUp N p hpN (cuspQ N x) = cuspQ N (ramifiedUpperTrace p x) := rfl
  rw [h, ramifiedUpperTrace]
  simp only [LinearMap.sum_apply, map_sum]

/-- Unlike at a good prime, there is no diagonal representative in the
ramified operator's action on an arbitrary oriented cusp edge. -/
theorem weightTwoUp_edge (N p : ℕ) [Fact p.Prime] (hpN : p ∣ N) (x y : ManinCusps) :
    weightTwoUp N p hpN (weightTwoCuspEdge N x y) =
      ∑ u : ZMod p, weightTwoCuspEdge N (primeHeckeCusp p (some u) x) (primeHeckeCusp p (some u) y) := by
  change weightTwoUp N p hpN (cuspQ N (cuspDivisorFromInfty y - cuspDivisorFromInfty x)) = _
  rw [weightTwoUp_apply_mk]
  apply Finset.sum_congr rfl
  intro u _
  rw [upperAct_edge, weightTwoCuspEdge_eq_mk]
  rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic.HeckeMatrix
