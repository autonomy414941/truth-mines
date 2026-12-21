module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.UnramifiedHecke
public import Mathlib.NumberTheory.Divisors

/-!
# Unramified Hecke operators and the prime-power recurrence

For every positive determinant coprime to the level, the upper-triangular
Hermite representatives classify left cosets of the usual Hecke matrices.
Right multiplication permutes the labels, so the sum acts on the existing
integral weight-two coinvariants. The prime-power recurrence follows
by splitting the products according to their two triangular families
and reading the upper triangular entry in base p.

See Stein, *Modular Forms: A Computational Approach*, Lemma 1.28,
and *Explicit Approaches to Modular Abelian Varieties*, Section 2.4.1, for the
classical representative convention and prime-power identity.
-/

@[expose] public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open HeckeMatrix

noncomputable section

private def upperInt (a d b : ℤ) : Mat2 := !![a, b; 0, d]

/-- A positive-determinant matrix satisfying the level condition is
reduced to upper triangular shape by the level subgroup when its
determinant is coprime to the level. -/
private theorem hecke_upper (N n : ℕ) (hn : 0 < n) (A : Mat2)
    (hdet : A.det = (n : ℤ)) (hN : (N : ℤ) ∣ A 1 0) (hcop : Nat.Coprime N n) :
    ∃ (g : SL(2, ℤ)) (a d : ℕ) (b : ℤ), g ∈ Gamma0 N ∧
      0 < a ∧ 0 < d ∧ a*d = n ∧ (g : Mat2)*A = upperInt a d b := by
  have hpos : 0 < (A 0 0).gcd (A 1 0) := by
    apply Nat.pos_of_ne_zero
    intro h0
    obtain ⟨ha, hc⟩ := Int.gcd_eq_zero_iff.mp h0
    have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    exact hnz (by simpa [Matrix.det_fin_two, ha, hc] using hdet.symm)
  obtain ⟨a, r, s, ha, hrs, h00, h10⟩ := Int.exists_gcd_one' hpos
  let u := Int.gcdA r s
  let v := Int.gcdB r s
  have huv : r*u+s*v = 1 := by
    simpa only [u, v, hrs, Nat.cast_one] using (Int.gcd_eq_gcd_ab r s).symm
  let g : SL(2, ℤ) := ⟨!![u, v; -s, r], by
    rw [Matrix.det_fin_two_of]
    calc
      _ = r*u+s*v := by ring
      _ = 1 := huv⟩
  let C : Mat2 := (g : Mat2) * A
  have hc00 : C 0 0 = (a : ℤ) := by
    change ((!![u, v; -s, r] : Mat2) * A) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h10]
    change u*(r*a)+v*(s*a) = _
    calc
      _ = (r*u+s*v)*a := by ring
      _ = _ := by rw [huv, one_mul]
  have hc10 : C 1 0 = 0 := by
    change ((!![u, v; -s, r] : Mat2) * A) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h10]
    change (-s)*(r*a)+r*(s*a) = 0
    ring
  have had : (a : ℤ)*C 1 1 = n := by
    have hdc : C.det = (n : ℤ) := by
      change ((g : Mat2)*A).det = _
      rw [det_mul, det_coe, one_mul, hdet]
    simpa only [Matrix.det_fin_two, hc00, hc10, mul_zero, sub_zero] using hdc
  have hadvd : a ∣ n := Int.natCast_dvd_natCast.mp ⟨C 1 1, had.symm⟩
  have hcopa : Int.gcd (N : ℤ) (a : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hcop.coprime_dvd_right hadvd
  have hsN : (N : ℤ) ∣ s := by
    apply Int.dvd_of_dvd_mul_left_of_gcd_one _ hcopa
    exact h10 ▸ hN
  have hg : g ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    change (((-s : ℤ) : ZMod N)) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_neg.mpr hsN)
  have hCpos : 0 < C 1 1 := by
    have han : 0 < (a : ℤ) := by exact_mod_cast ha
    have hnn : 0 < (n : ℤ) := by exact_mod_cast hn
    have hp : 0 < (a : ℤ)*C 1 1 := had.symm ▸ hnn
    exact pos_of_mul_pos_right hp han.le
  let d := (C 1 1).toNat
  have hdcast : (d : ℤ) = C 1 1 := Int.toNat_of_nonneg hCpos.le
  have hd : 0 < d := by exact_mod_cast (hdcast.symm ▸ hCpos)
  have had' : a*d = n := by
    have h : (a : ℤ)*(d : ℤ) = n := hdcast.symm ▸ had
    exact_mod_cast h
  refine ⟨g, a, d, C 0 1, hg, ha, hd, had', ?_⟩
  change C = _
  ext i j
  fin_cases i <;> fin_cases j
  · exact hc00
  · rfl
  · exact hc10
  · exact hdcast.symm

/-- The standard representatives at every positive determinant prime to
the level, with the upper right entry in [0,d). -/
private theorem hecke_upper_normalized (N n : ℕ) (hn : 0 < n) (A : Mat2)
    (hdet : A.det = (n : ℤ)) (hN : (N : ℤ) ∣ A 1 0) (hcop : Nat.Coprime N n) :
    ∃ (g : SL(2, ℤ)) (a d b : ℕ), g ∈ Gamma0 N ∧
      0 < a ∧ 0 < d ∧ b < d ∧ a*d = n ∧ (g : Mat2)*A = upperInt a d b := by
  obtain ⟨g,a,d,b,hg,ha,hd,had,he⟩ := hecke_upper N n hn A hdet hN hcop
  let q := b / (d : ℤ)
  let b' := (b % (d : ℤ)).toNat
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  have hb' : (b' : ℤ) = b % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hd'.ne')
  have hlt : b' < d := by
    have hb : (b' : ℤ) < (d : ℤ) := hb'.symm ▸ Int.emod_lt_of_pos b hd'
    exact_mod_cast hb
  refine ⟨translSL (-q)*g, a, d, b', (Gamma0 N).mul_mem (translSL_mem N _) hg,
    ha, hd, hlt, had, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, mul_assoc, he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [translSL, translationMatrix, upperInt, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hb']
  have hh := Int.emod_add_ediv_mul b (d : ℤ)
  dsimp [q]
  linarith only [hh]


/-- Normalized upper-triangular matrices with positive diagonal occur at
most once in any left integral modular coset. -/
private theorem upper_normalized_unique (a d b a' d' b' : ℕ)
    (ha : 0 < a) (ha' : 0 < a') (hb : b < d) (hb' : b' < d')
    (g : SL(2, ℤ)) (he : (g : Mat2) * upperInt a d b = upperInt a' d' b') :
    a = a' ∧ d = d' ∧ b = b' := by
  have hv (i j : Fin 2) := congrArg (fun M : Mat2 => M i j) he
  have h10 : g 1 0 * (a : ℤ) = 0 := by
    simpa [upperInt, Matrix.mul_apply, Fin.sum_univ_two] using hv 1 0
  have h00 : g 0 0 * (a : ℤ) = (a' : ℤ) := by
    simpa [upperInt, Matrix.mul_apply, Fin.sum_univ_two] using hv 0 0
  have h11 : g 1 0 * (b : ℤ) + g 1 1 * (d : ℤ) = (d' : ℤ) := by
    simpa [upperInt, Matrix.mul_apply, Fin.sum_univ_two] using hv 1 1
  have h01 : g 0 0 * (b : ℤ) + g 0 1 * (d : ℤ) = (b' : ℤ) := by
    simpa [upperInt, Matrix.mul_apply, Fin.sum_univ_two] using hv 0 1
  have haz : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have h10z : g 1 0 = 0 := (mul_eq_zero.mp h10).resolve_right haz
  have hdet : g 0 0 * g 1 1 = 1 := by
    simpa only [det_fin_two, h10z, mul_zero, sub_zero] using det_coe g
  have hpos : 0 < g 0 0 := by
    apply pos_of_mul_pos_left _ (by positivity : (0 : ℤ) ≤ a)
    rw [h00]
    exact_mod_cast ha'
  have ⟨hg0, hg1⟩ : g 0 0 = 1 ∧ g 1 1 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with h | h
    · exact h
    · exfalso
      linarith only [h.1, hpos]
  have hea : a = a' := by
    rw [hg0, one_mul] at h00
    exact_mod_cast h00
  have hed : d = d' := by
    rw [h10z, zero_mul, hg1, one_mul, zero_add] at h11
    exact_mod_cast h11
  subst d'
  rw [hg0, one_mul] at h01
  have hm := congrArg (fun t : ℤ => t % (d : ℤ)) h01
  have hmb : (b : ℤ) % (d : ℤ) = (b : ℤ) :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hb)
  have hmb' : (b' : ℤ) % (d : ℤ) = (b' : ℤ) :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hb')
  rw [Int.add_mul_emod_self_right, hmb, hmb'] at hm
  exact ⟨hea, rfl, by exact_mod_cast hm⟩


/-- Index the Hermite representatives by the lower-right divisor and the
upper-right residue, so that the diagonal is forced by the determinant. -/
abbrev UnramifiedHeckeIndex (n : ℕ) := Σ d : ↥n.divisors, Fin d.val

@[no_expose] def unramifiedHeckeRepresentative (n : ℕ) (i : UnramifiedHeckeIndex n) : Mat2 :=
  upperInt (n / i.1.val : ℕ) i.1.val i.2.val

/-- The normalized representative for divisor d and residue b. -/
theorem unramifiedHeckeRepresentative_eq (n : ℕ) (i : UnramifiedHeckeIndex n) :
    unramifiedHeckeRepresentative n i = !![((n / i.1.val : ℕ) : ℤ), i.2.val; 0, i.1.val] := by
  rw [unramifiedHeckeRepresentative, upperInt]

private theorem hnfAt_det (n : ℕ) (i : UnramifiedHeckeIndex n) : (unramifiedHeckeRepresentative n i).det = (n : ℤ) := by
  simp only [unramifiedHeckeRepresentative, upperInt, Matrix.det_fin_two_of, mul_zero, sub_zero]
  exact_mod_cast Nat.div_mul_cancel (Nat.mem_divisors.mp i.1.property).1

private theorem hnfAt_diag_pos (n : ℕ) (i : UnramifiedHeckeIndex n) : 0 < n / i.1.val := by
  have ⟨hd, hn⟩ := Nat.mem_divisors.mp i.1.property
  apply Nat.pos_of_ne_zero
  intro hz
  have he := Nat.div_mul_cancel hd
  rw [hz, zero_mul] at he
  exact hn he.symm

private theorem hnfAt_exists (N n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime N n)
    (A : Mat2) (hdet : A.det = (n : ℤ)) (hN : (N : ℤ) ∣ A 1 0) :
    ∃ (i : UnramifiedHeckeIndex n) (g : SL(2, ℤ)), g ∈ Gamma0 N ∧ (g : Mat2) * A = unramifiedHeckeRepresentative n i := by
  obtain ⟨g, a, d, b, hg, ha, hd, hb, had, he⟩ := hecke_upper_normalized N n hn A hdet hN hcop
  have hdvd : d ∣ n := ⟨a, by rw [← had, mul_comm]⟩
  let i : UnramifiedHeckeIndex n := ⟨⟨d, Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩⟩, ⟨b,hb⟩⟩
  have ha' : n / d = a := by rw [← had, Nat.mul_div_cancel _ hd]
  exact ⟨i, g, hg, by simpa [unramifiedHeckeRepresentative, i, ha'] using he⟩

private theorem hnfAt_unique (n : ℕ) (i j : UnramifiedHeckeIndex n) (g : SL(2, ℤ))
    (he : (g : Mat2) * unramifiedHeckeRepresentative n i = unramifiedHeckeRepresentative n j) : i = j := by
  obtain ⟨_, hdval, hbval⟩ :=
    upper_normalized_unique (n / i.1.val) i.1.val i.2.val (n / j.1.val) j.1.val j.2.val
      (hnfAt_diag_pos n i) (hnfAt_diag_pos n j) i.2.isLt j.2.isLt g he
  rcases i with ⟨⟨d, hd⟩, ⟨b, hb⟩⟩
  rcases j with ⟨⟨d', hd'⟩, ⟨b', hb'⟩⟩
  change d = d' at hdval
  change b = b' at hbval
  subst d'
  subst b'
  rfl

/-- Every positive determinant-n matrix satisfying the level condition lies
in exactly one normalized Gamma0 left coset. -/
theorem unramifiedHeckeRepresentative_existsUnique (N n : ℕ) (hn : 0 < n) (hc : Nat.Coprime N n)
    (A : Mat2) (hdet : A.det = (n : ℤ)) (hN : (N : ℤ) ∣ A 1 0) :
    ∃! i : UnramifiedHeckeIndex n, ∃ g : SL(2, ℤ), g ∈ Gamma0 N ∧ (g : Mat2) * A = unramifiedHeckeRepresentative n i := by
  obtain ⟨i, g, hg, hgi⟩ := hnfAt_exists N n hn hc A hdet hN
  refine ⟨i, ⟨g,hg,hgi⟩, ?_⟩
  rintro j ⟨h, hh, hhj⟩
  apply hnfAt_unique n j i (g*h⁻¹)
  have hinv : ((h⁻¹ : SL(2, ℤ)) : Mat2) * (h : Mat2) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc
    _ = ((g : Mat2) * ((h⁻¹ : SL(2, ℤ)) : Mat2)) * ((h : Mat2) * A) := by
      rw [hhj, Matrix.SpecialLinearGroup.coe_mul]
    _ = (g : Mat2) * A := by rw [mul_assoc, ← mul_assoc ((h⁻¹ : SL(2, ℤ)) : Mat2), hinv, one_mul]
    _ = _ := hgi


private theorem hnfAt_refactor (N n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime N n)
    (a : Gamma0 N) (i : UnramifiedHeckeIndex n) :
    ∃ (j : UnramifiedHeckeIndex n) (g : SL(2, ℤ)), g ∈ Gamma0 N ∧
      (g : Mat2) * unramifiedHeckeRepresentative n j = unramifiedHeckeRepresentative n i * ((a.val : SL(2, ℤ)) : Mat2) := by
  let A := unramifiedHeckeRepresentative n i * ((a.val : SL(2, ℤ)) : Mat2)
  have hdet : A.det = (n : ℤ) := by simp [A, Matrix.det_mul, hnfAt_det]
  have hdiv : (N : ℤ) ∣ a.val 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp a.property)
  have hdivA : (N : ℤ) ∣ A 1 0 := by
    change (N : ℤ) ∣ (unramifiedHeckeRepresentative n i * (a.val : Mat2)) 1 0
    simpa [unramifiedHeckeRepresentative, upperInt, Matrix.mul_apply, Fin.sum_univ_two] using dvd_mul_of_dvd_right hdiv (i.1.val : ℤ)
  obtain ⟨j, g, hg, he⟩ := hnfAt_exists N n hn hcop A hdet hdivA
  refine ⟨j, g⁻¹, (Gamma0 N).inv_mem hg, ?_⟩
  rw [← he, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mul]

private noncomputable def hnfIndex (N n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime N n)
    (a : Gamma0 N) (i : UnramifiedHeckeIndex n) : UnramifiedHeckeIndex n :=
  (hnfAt_refactor N n hn hcop a i).choose

private theorem hnfIndex_inv (N n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime N n)
    (a : Gamma0 N) (i : UnramifiedHeckeIndex n) :
    hnfIndex N n hn hcop a⁻¹ (hnfIndex N n hn hcop a i) = i := by
  let j := hnfIndex N n hn hcop a i
  let k := hnfIndex N n hn hcop a⁻¹ j
  obtain ⟨g, _, hg⟩ := (hnfAt_refactor N n hn hcop a i).choose_spec
  obtain ⟨h, _, hh⟩ := (hnfAt_refactor N n hn hcop a⁻¹ j).choose_spec
  change (g : Mat2) * unramifiedHeckeRepresentative n j = unramifiedHeckeRepresentative n i * (a.val : Mat2) at hg
  change (h : Mat2) * unramifiedHeckeRepresentative n k = unramifiedHeckeRepresentative n j * ((a.val⁻¹ : SL(2, ℤ)) : Mat2) at hh
  apply hnfAt_unique n k i (g*h)
  rw [Matrix.SpecialLinearGroup.coe_mul, mul_assoc, hh, ← mul_assoc, hg, mul_assoc,
    ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, mul_one]

/-- Right multiplication by a level element permutes the normalized left
cosets for every positive determinant prime to the level. -/
private noncomputable def hnfIndexPerm (N n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime N n)
    (a : Gamma0 N) : Equiv.Perm (UnramifiedHeckeIndex n) where
  toFun := hnfIndex N n hn hcop a
  invFun := hnfIndex N n hn hcop a⁻¹
  left_inv := hnfIndex_inv N n hn hcop a
  right_inv x := by simpa only [inv_inv] using hnfIndex_inv N n hn hcop a⁻¹ x


/-- Every representative at a positive determinant is nonsingular. -/
theorem unramifiedHeckeRepresentative_det_ne_zero (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) :
    (unramifiedHeckeRepresentative n i).det ≠ 0 := by rw [hnfAt_det]; exact_mod_cast hn.ne'

/-- The normalized determinant-n representative in rational GL₂. -/
@[no_expose] def unramifiedHeckeMatrix (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) : Gq :=
  ratGL (unramifiedHeckeRepresentative n i) (unramifiedHeckeRepresentative_det_ne_zero n hn i)

theorem unramifiedHeckeMatrix_det (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) :
    (unramifiedHeckeMatrix n hn i).det.val = (n : ℚ) := by
  rw [unramifiedHeckeMatrix,ratGL_det_val,hnfAt_det,Int.cast_natCast]

theorem unramifiedHeckeMatrix_val (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) :
    (unramifiedHeckeMatrix n hn i).val =
      (Int.castRingHom ℚ).mapMatrix (unramifiedHeckeRepresentative n i) := by
  rw [unramifiedHeckeMatrix,ratGL_val]

/-- Right level multiplication permutes the same determinant-n left-coset
representatives that act on integral cusp divisors. -/
theorem unramifiedHeckeMatrix_right_perm (N n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime N n)
    (a : Gamma0 N) :
    ∃ σ : Equiv.Perm (UnramifiedHeckeIndex n), ∀ i, ∃ z : Gamma0 N,
      unramifiedHeckeMatrix n hn i * mapGL ℚ a.val =
        mapGL ℚ z.val * unramifiedHeckeMatrix n hn (σ i) := by
  let σ := hnfIndexPerm N n hn hcop a
  refine ⟨σ,fun i ↦ ?_⟩
  obtain ⟨z,hz,he⟩ := (hnfAt_refactor N n hn hcop a i).choose_spec
  exact ⟨⟨z,hz⟩,ratGL_mul_refactor _ _ _ _ a.val z he.symm⟩

/-- A normalized Hecke representative acts on degree-zero cusp divisors. -/
def unramifiedHeckeRepresentativeAct (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) :
    Module.End ℤ CuspDegreeZero :=
  matrixAct (unramifiedHeckeRepresentative n i) (unramifiedHeckeRepresentative_det_ne_zero n hn i)

private def fullHeckeTrace (n : ℕ) (hn : 0 < n) : Module.End ℤ CuspDegreeZero :=
  ∑ i, unramifiedHeckeRepresentativeAct n hn i

private theorem fullTrace_comp_integral (N n : ℕ) (hn : 0 < n)
    (hcop : Nat.Coprime N n) (a : Gamma0Projective N) :
    (cuspQ N ∘ₗ fullHeckeTrace n hn) ∘ₗ cuspDegreeZeroRep (Gamma0Projective N) a =
      cuspQ N ∘ₗ fullHeckeTrace n hn := by
  obtain ⟨z, hzΓ, hz⟩ := Subgroup.mem_map.mp a.property
  let zΓ : Gamma0 N := ⟨z, hzΓ⟩
  let σ := hnfIndexPerm N n hn hcop zΓ
  have h (i : UnramifiedHeckeIndex n) (x : CuspDegreeZero) :
      cuspQ N (unramifiedHeckeRepresentativeAct n hn i (cuspDegreeZeroRep (Gamma0Projective N) a x)) =
        cuspQ N (unramifiedHeckeRepresentativeAct n hn (σ i) x) := by
    obtain ⟨g, hgΓ, hfact⟩ := (hnfAt_refactor N n hn hcop zΓ i).choose_spec
    let a' : Gamma0Projective N := ⟨projectiveModularQuotient g, ⟨g, hgΓ, rfl⟩⟩
    have hf : (g : Mat2) * unramifiedHeckeRepresentative n (σ i) = unramifiedHeckeRepresentative n i * (z : Mat2) := hfact
    have hlin : unramifiedHeckeRepresentativeAct n hn i * cuspDegreeZeroRep (Gamma0Projective N) a =
        cuspDegreeZeroRep (Gamma0Projective N) a' * unramifiedHeckeRepresentativeAct n hn (σ i) := by
      unfold unramifiedHeckeRepresentativeAct
      rw [← matrixAct_integral _ a z hz, ← matrixAct_integral _ a' g rfl,
        ← matrixAct_mul, ← matrixAct_mul]
      exact matrixAct_eq _ _ hf.symm
    have hx := LinearMap.congr_fun hlin x
    change unramifiedHeckeRepresentativeAct n hn i (cuspDegreeZeroRep (Gamma0Projective N) a x) =
      cuspDegreeZeroRep (Gamma0Projective N) a' (unramifiedHeckeRepresentativeAct n hn (σ i) x) at hx
    rw [hx]
    exact Representation.Coinvariants.mk_self_apply _ _ _
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, fullHeckeTrace, LinearMap.sum_apply, map_sum]
  calc
    _ = ∑ i, cuspQ N (unramifiedHeckeRepresentativeAct n hn (σ i) x) := Finset.sum_congr rfl fun i _ => h i x
    _ = _ := Equiv.sum_comp σ (fun i => cuspQ N (unramifiedHeckeRepresentativeAct n hn i x))

/-- Classical determinant-n Hecke operator on actual integral weight-two
symbols, for every positive n prime to the level. -/
@[no_expose] def weightTwoHecke (N n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime N n) :
    Module.End ℤ (WeightTwoSymbols (Gamma0Projective N)) :=
  Representation.Coinvariants.lift (cuspDegreeZeroRep (Gamma0Projective N))
    (cuspQ N ∘ₗ fullHeckeTrace n hn) (fullTrace_comp_integral N n hn hcop)

private theorem weightTwoHecke_mk (N n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime N n)
    (x : CuspDegreeZero) :
    weightTwoHecke N n hn hcop (cuspQ N x) = cuspQ N (fullHeckeTrace n hn x) := rfl

/-- On the class of a cusp divisor the Hecke action is the full matrix
sum projected to coinvariants. -/
theorem weightTwoHecke_apply_mk (N n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime N n)
    (x : CuspDegreeZero) :
    weightTwoHecke N n hn hcop (cuspQ N x) =
      ∑ i, cuspQ N (unramifiedHeckeRepresentativeAct n hn i x) := by
  rw [weightTwoHecke_mk, fullHeckeTrace]
  simp only [LinearMap.sum_apply, map_sum]

/-- Action of a normalized determinant-n representative on actual cusps. -/
@[no_expose] def unramifiedHeckeCusp (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) (x : ManinCusps) :
    ManinCusps := rationalCuspTranslate (ratGL (unramifiedHeckeRepresentative n i) (unramifiedHeckeRepresentative_det_ne_zero n hn i)) x

/-- On individual cusp points the existing right level action permutes the
Hecke representatives, with a left level change at each representative. -/
theorem unramifiedHeckeCusp_translate_perm (N n : ℕ) (hn : 0 < n)
    (hcop : Nat.Coprime N n) (a : Gamma0Projective N) :
    ∃ σ : Equiv.Perm (UnramifiedHeckeIndex n), ∀ i, ∃ z : Gamma0Projective N, ∀ x,
      unramifiedHeckeCusp n hn i (maninCuspTranslate a.val x) =
        maninCuspTranslate z.val (unramifiedHeckeCusp n hn (σ i) x) := by
  obtain ⟨g, hgΓ, hg⟩ := Subgroup.mem_map.mp a.property
  let gΓ : Gamma0 N := ⟨g, hgΓ⟩
  let σ := hnfIndexPerm N n hn hcop gΓ
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨z, hzΓ, h⟩ := (hnfAt_refactor N n hn hcop gΓ i).choose_spec
  let zΓ : Gamma0Projective N := ⟨projectiveModularQuotient z, ⟨z, hzΓ, rfl⟩⟩
  refine ⟨zΓ, fun x => ?_⟩
  have he : (z : Mat2) * unramifiedHeckeRepresentative n (σ i) =
      unramifiedHeckeRepresentative n i * (g : Mat2) := h
  rw [← hg]
  exact rationalCuspTranslate_refactor _ _
    (unramifiedHeckeRepresentative_det_ne_zero n hn i)
    (unramifiedHeckeRepresentative_det_ne_zero n hn (σ i)) g z he.symm x

/-- The normalized determinant-n representative acts affinely on actual
cusp values, and fixes infinity. -/
theorem unramifiedHeckeCusp_val (n : ℕ) (hn : 0 < n) (i : UnramifiedHeckeIndex n) (x : ManinCusps) :
    (unramifiedHeckeCusp n hn i x).val =
      OnePoint.map (fun z : ℝ => ((n / i.1.val : ℕ) * z + i.2.val) / i.1.val) x.val := by
  have hd : i.1.val ∣ n := (Nat.mem_divisors.mp i.1.property).1
  have hdn : i.1.val ≠ 0 := fun he => hn.ne' (by simpa [he] using hd)
  have hdz : (i.1.val : ℤ) ≠ 0 := by exact_mod_cast hdn
  simpa only [unramifiedHeckeCusp, unramifiedHeckeRepresentative, upperInt, Int.cast_natCast] using
    upperCusp_val (n / i.1.val : ℕ) i.2.val i.1.val hdz
      (unramifiedHeckeRepresentative_det_ne_zero n hn i) x

/-- The determinant-n Hecke operator acts by the usual normalized
representative sum on any cusp edge. -/
theorem weightTwoHecke_edge (N n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime N n) (x y : ManinCusps) :
    weightTwoHecke N n hn hcop (weightTwoCuspEdge N x y) =
      ∑ i, weightTwoCuspEdge N (unramifiedHeckeCusp n hn i x) (unramifiedHeckeCusp n hn i y) := by
  change weightTwoHecke N n hn hcop (cuspQ N (cuspDivisorFromInfty y - cuspDivisorFromInfty x)) = _
  rw [weightTwoHecke_mk]
  simp only [fullHeckeTrace, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change cuspQ N (rationalDegreeZeroRep (ratGL (unramifiedHeckeRepresentative n i) (unramifiedHeckeRepresentative_det_ne_zero n hn i))
    (cuspDivisorFromInfty y - cuspDivisorFromInfty x)) = _
  rw [rationalDegreeZeroRep_edge]
  rfl


private noncomputable def powerDivisorEquiv (p r : ℕ) [Fact p.Prime] :
    Fin (r+1) ≃ ↥(p^r).divisors :=
  Equiv.ofBijective (fun j => ⟨p^j.val, Nat.mem_divisors.mpr
    ⟨pow_dvd_pow p (Nat.le_of_lt_succ j.isLt), pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩⟩) (by
    constructor
    · intro i j h
      exact Fin.ext (Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le (congrArg Subtype.val h))
    · intro d
      obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow (Fact.out : Nat.Prime p)).mp (Nat.mem_divisors.mp d.property).1
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, Subtype.ext he.symm⟩)

private abbrev PowerHeckeIndex (p r : ℕ) := Σ j : Fin (r+1), Fin (p^j.val)

private noncomputable def powerHeckeIndexEquiv (p r : ℕ) [Fact p.Prime] :
    PowerHeckeIndex p r ≃ UnramifiedHeckeIndex (p^r) :=
  Equiv.sigmaCongr (powerDivisorEquiv p r) (fun _ => Equiv.refl _)

private def powerHeckeAt (p r : ℕ) (j : Fin (r+1)) (b : Fin (p^j.val)) : Mat2 :=
  upperInt ((p : ℤ)^(r-j.val)) ((p : ℤ)^j.val) b.val

private theorem hnfAt_power (p r : ℕ) [Fact p.Prime] (j : Fin (r+1)) (b : Fin (p^j.val)) :
    unramifiedHeckeRepresentative (p^r) (powerHeckeIndexEquiv p r ⟨j,b⟩) = powerHeckeAt p r j b := by
  have hpr : p^r = p^(r-j.val) * p^j.val := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
  have hq : p^r / p^j.val = p^(r-j.val) := by rw [hpr, Nat.mul_div_cancel _ (pow_pos (Fact.out : Nat.Prime p).pos _)]
  change upperInt (p^r / p^j.val : ℕ) (p^j.val : ℕ) b.val = _
  simp [hq, powerHeckeAt]

private theorem powerHeckeAt_det_ne (p r : ℕ) [Fact p.Prime] (j : Fin (r+1)) (b : Fin (p^j.val)) :
    (powerHeckeAt p r j b).det ≠ 0 := by
  simp [powerHeckeAt, upperInt, Matrix.det_fin_two, (Fact.out : Nat.Prime p).ne_zero]

/-- For prime determinant the same rational representatives are the
diagonal matrix and the p upper-triangular matrices. -/
theorem sum_unramifiedHeckeMatrix_prime {A : Type*} [AddCommMonoid A] (p : ℕ) [Fact p.Prime]
    (F : Gq → A) :
    (∑ i, F (unramifiedHeckeMatrix p (Fact.out : p.Prime).pos i)) =
      ∑ i : Option (ZMod p), F (primeHeckeMatrix p i) := by
  let M (j : Fin 2) (b : Fin (p^j.val)) : Gq := ratGL (powerHeckeAt p 1 j b) (powerHeckeAt_det_ne p 1 j b)
  have reindex : (∑ i, F (unramifiedHeckeMatrix (p^1) (pow_pos (Fact.out : p.Prime).pos 1) i)) =
      ∑ j : Fin 2, ∑ b, F (M j b) := by
    rw [← Fintype.sum_sigma', ← Equiv.sum_comp (powerHeckeIndexEquiv p 1)
      (fun i ↦ F (unramifiedHeckeMatrix (p^1) (pow_pos (Fact.out : p.Prime).pos 1) i))]
    apply Finset.sum_congr rfl
    rintro ⟨j,b⟩ _
    congr 1
    apply Units.ext
    dsimp only [unramifiedHeckeMatrix,M]
    rw [ratGL_val,ratGL_val,hnfAt_power]
  let total (n : ℕ) : A := if hn : 0 < n then ∑ i, F (unramifiedHeckeMatrix n hn i) else 0
  have htotal : total (p^1) = ∑ j : Fin 2, ∑ b, F (M j b) := by
    simpa only [total, dite_eq_left (pow_pos (Fact.out : p.Prime).pos 1)] using reindex
  rw [pow_one] at htotal
  have hp := (Fact.out : p.Prime).pos
  simp only [total,dite_eq_left hp] at htotal
  rw [htotal, Fin.sum_univ_two, Fintype.sum_option]
  change (∑ b : Fin 1, F (M 0 b)) + _ = _
  rw [Fin.sum_univ_one]
  congr 1
  · change F (M 0 ⟨0,by simp⟩) = F (primeHeckeMatrix p none)
    rw [primeHeckeMatrix_none]
    congr 1
    apply Units.ext
    dsimp only [M]
    rw [ratGL_val,ratGL_val]
    simp [powerHeckeAt,upperInt,heckeD]
  · let e : ZMod p ≃ Fin (p^((1 : Fin 2).val)) :=
      (ZMod.finEquiv p).symm.toEquiv.trans (finCongr (pow_one p).symm)
    rw [← Equiv.sum_comp e (fun i ↦ F (M 1 i))]
    apply Finset.sum_congr rfl
    intro b _
    rw [primeHeckeMatrix_some]
    have hv : (e b).val = b.val := by
      cases p with
      | zero => exact (Fact.out : Nat.Prime 0).ne_zero rfl |>.elim
      | succ p => rfl
    congr 1
    apply Units.ext
    dsimp only [M]
    rw [ratGL_val,ratGL_val]
    simp [powerHeckeAt,upperInt,heckeU,hv]

private def powerMatAct (p r : ℕ) [Fact p.Prime] (j : Fin (r+1)) (b : Fin (p^j.val)) :
    Module.End ℤ CuspDegreeZero := matrixAct (powerHeckeAt p r j b) (powerHeckeAt_det_ne p r j b)

private def powerTrace (p r : ℕ) [Fact p.Prime] : Module.End ℤ CuspDegreeZero :=
  ∑ j : Fin (r+1), ∑ b : Fin (p^j.val), powerMatAct p r j b

private theorem fullTrace_power (p r : ℕ) [Fact p.Prime] :
    fullHeckeTrace (p^r) (pow_pos (Fact.out : Nat.Prime p).pos _) = powerTrace p r := by
  rw [fullHeckeTrace, powerTrace, ← Fintype.sum_sigma']
  rw [← Equiv.sum_comp (powerHeckeIndexEquiv p r) (unramifiedHeckeRepresentativeAct (p^r) _)]
  apply Finset.sum_congr rfl
  rintro ⟨j,b⟩ _
  exact matrixAct_eq _ _ (hnfAt_power p r j b)

private def powerDigitEquiv (p j : ℕ) : Fin p × Fin (p^j) ≃ Fin (p^(j+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' p j).symm)

private theorem powerDigitEquiv_val (p j : ℕ) (t : Fin p) (b : Fin (p^j)) :
    (powerDigitEquiv p j (t,b)).val = b.val+p^j*t.val := rfl

private theorem upperAct_mul_powerMatAct (p r : ℕ) [Fact p.Prime] (t : ZMod p)
    (j : Fin (r+1)) (b : Fin (p^j.val)) :
    upperAct p t * powerMatAct p r j b =
      powerMatAct p (r+1) j.succ (powerDigitEquiv p j.val ((ZMod.finEquiv p).symm t,b)) := by
  rw [upperAct, powerMatAct, ← matrixAct_mul, powerMatAct]
  apply matrixAct_eq
  have hv : ((ZMod.finEquiv p).symm t).val = t.val := by
    cases p with
    | zero => exact (Fact.out : Nat.Prime 0).ne_zero rfl |>.elim
    | succ p => rfl
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [heckeU, powerHeckeAt, upperInt, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, powerDigitEquiv_val, hv] <;> ring

private theorem diagAct_mul_powerMatAct_succ (p r : ℕ) [Fact p.Prime] (t : Fin p)
    (j : Fin (r+1)) (b : Fin (p^j.val)) :
    diagAct p * powerMatAct p (r+1) j.succ (powerDigitEquiv p j.val (t,b)) =
      translAct t.val * powerMatAct p r j b := by
  rw [diagAct, powerMatAct, ← matrixAct_mul, translAct, powerMatAct, ← matrixAct_mul]
  calc
    _ = matrixAct ((p : ℤ) • (translationMatrix t.val * powerHeckeAt p r j b))
      (det_smul_nonzero p _ (prime_cast_ne_zero p)
        (by rw [Matrix.det_mul]; exact mul_ne_zero (by simp [translationMatrix, Matrix.det_fin_two]) (powerHeckeAt_det_ne p r j b))) := by
      apply matrixAct_eq
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [heckeD, translationMatrix, powerHeckeAt, upperInt, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, powerDigitEquiv_val] <;> ring_nf
      all_goals simp
    _ = _ := matrixAct_scale p _ (prime_cast_ne_zero p) _



private def initPowerAct (p r : ℕ) [Fact p.Prime] : Module.End ℤ CuspDegreeZero :=
  powerMatAct p r (0 : Fin (r+1)) ⟨0, by simp⟩

private theorem powerTrace_split (p r : ℕ) [Fact p.Prime] :
    powerTrace p (r+1) = initPowerAct p (r+1) +
      ∑ j : Fin (r+1), ∑ b : Fin (p^j.succ.val), powerMatAct p (r+1) j.succ b := by
  rw [powerTrace, Fin.sum_univ_succ, initPowerAct]
  congr 1
  exact Fin.sum_univ_one _

private theorem diagAct_mul_initPowerAct (p r : ℕ) [Fact p.Prime] :
    diagAct p * initPowerAct p r = initPowerAct p (r+1) := by
  rw [diagAct, initPowerAct, powerMatAct, ← matrixAct_mul, initPowerAct, powerMatAct]
  apply matrixAct_eq
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [heckeD, powerHeckeAt, upperInt, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, mul_comm]

private theorem upperAct_mul_powerLayer (p r : ℕ) [Fact p.Prime] (j : Fin (r+1)) :
    (∑ t : ZMod p, ∑ b : Fin (p^j.val), upperAct p t * powerMatAct p r j b) =
      ∑ c : Fin (p^j.succ.val), powerMatAct p (r+1) j.succ c := by
  let e : ZMod p × Fin (p^j.val) ≃ Fin (p^j.succ.val) :=
    (Equiv.prodCongr (ZMod.finEquiv p).symm.toEquiv (Equiv.refl _)).trans (powerDigitEquiv p j.val)
  simp only [upperAct_mul_powerMatAct]
  calc
    _ = ∑ tb : ZMod p × Fin (p^j.val), powerMatAct p (r+1) j.succ (e tb) :=
      (Fintype.sum_prod_type (fun tb : ZMod p × Fin (p^j.val) => powerMatAct p (r+1) j.succ (e tb))).symm
    _ = _ := Equiv.sum_comp e (powerMatAct p (r+1) j.succ)

private theorem upperAct_mul_powerTrace (p r : ℕ) [Fact p.Prime] :
    (∑ t : ZMod p, upperAct p t) * powerTrace p r =
      ∑ j : Fin (r+1), ∑ c : Fin (p^j.succ.val), powerMatAct p (r+1) j.succ c := by
  simp only [powerTrace, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  exact upperAct_mul_powerLayer p r j

private theorem cuspQ_diagAct_mul_powerLayer (N p r : ℕ) [Fact p.Prime]
    (j : Fin (r+1)) (x : CuspDegreeZero) :
    (∑ b : Fin (p^j.succ.val), cuspQ N ((diagAct p * powerMatAct p (r+1) j.succ b) x)) =
      (p : ℤ) • ∑ b : Fin (p^j.val), cuspQ N (powerMatAct p r j b x) := by
  let f : Fin (p^j.succ.val) → WeightTwoSymbols (Gamma0Projective N) :=
    fun b => cuspQ N ((diagAct p * powerMatAct p (r+1) j.succ b) x)
  have hs (t : Fin p) (b : Fin (p^j.val)) :
      f (powerDigitEquiv p j.val (t,b)) = cuspQ N (powerMatAct p r j b x) := by
    change cuspQ N ((diagAct p * powerMatAct p (r+1) j.succ (powerDigitEquiv p j.val (t,b))) x) = _
    rw [diagAct_mul_powerMatAct_succ]
    exact cuspQ_translAct N t.val (powerMatAct p r j b x)
  change (∑ b, f b) = _
  calc
    _ = ∑ tb : Fin p × Fin (p^j.val), f (powerDigitEquiv p j.val tb) :=
      (Equiv.sum_comp (powerDigitEquiv p j.val) f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [hs]

private theorem cuspQ_diagAct_mul_powerTrace (N p r : ℕ) [Fact p.Prime] (x : CuspDegreeZero) :
    cuspQ N ((diagAct p * powerTrace p (r+1)) x) =
      cuspQ N (initPowerAct p (r+2) x) + (p : ℤ) • cuspQ N (powerTrace p r x) := by
  rw [powerTrace_split p r, mul_add, diagAct_mul_initPowerAct]
  simp only [powerTrace, Finset.mul_sum, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum,
    cuspQ_diagAct_mul_powerLayer, Finset.smul_sum]

private theorem cuspQ_primeTrace_mul_powerTrace (N p r : ℕ) [Fact p.Prime] (x : CuspDegreeZero) :
    cuspQ N ((primeTrace p * powerTrace p (r+1)) x) =
      cuspQ N (powerTrace p (r+2) x) + (p : ℤ) • cuspQ N (powerTrace p r x) := by
  rw [primeTrace_split, add_mul, upperAct_mul_powerTrace, LinearMap.add_apply, map_add,
    cuspQ_diagAct_mul_powerTrace, powerTrace_split p (r+1), LinearMap.add_apply, map_add]
  abel

/-- The full unramified prime-power recurrence for the independently
defined normalized determinant operators on integral modular symbols. -/
theorem weightTwoHeckePrime_mul_primePower (N p r : ℕ) [Fact p.Prime] (hcop : Nat.Coprime N p) :
    weightTwoHeckePrime N p (by simpa [Int.gcd] using hcop) *
      weightTwoHecke N (p^(r+1)) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _) =
    weightTwoHecke N (p^(r+2)) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _) +
      (p : ℤ) • weightTwoHecke N (p^r) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _) := by
  apply Representation.Coinvariants.hom_ext
  apply LinearMap.ext
  intro x
  have hZ : Int.gcd (N : ℤ) (p : ℤ) = 1 := by simpa [Int.gcd] using hcop
  have hpw (i : ℕ) : 0 < p^i := pow_pos (Fact.out : Nat.Prime p).pos i
  change weightTwoHeckePrime N p hZ
      (weightTwoHecke N (p^(r+1)) (hpw _) (hcop.pow_right _) (cuspQ N x)) =
    weightTwoHecke N (p^(r+2)) (hpw _) (hcop.pow_right _) (cuspQ N x) +
      (p : ℤ) • weightTwoHecke N (p^r) (hpw _) (hcop.pow_right _) (cuspQ N x)
  rw [weightTwoHecke_mk, weightTwoHeckePrime_mk, weightTwoHecke_mk, weightTwoHecke_mk,
    fullTrace_power, fullTrace_power, fullTrace_power]
  exact cuspQ_primeTrace_mul_powerTrace N p r x


private theorem powerTrace_one (p : ℕ) [Fact p.Prime] : powerTrace p 1 = primeTrace p := by
  rw [primeTrace_split, powerTrace_split p 0]
  have hd : initPowerAct p 1 = diagAct p := by
    rw [initPowerAct, powerMatAct, diagAct]
    apply matrixAct_eq
    simp [powerHeckeAt, upperInt, heckeD]
  rw [hd, Fin.sum_univ_one]
  congr 1
  let e : ZMod p ≃ Fin (p^((0 : Fin 1).succ.val)) :=
    (ZMod.finEquiv p).symm.toEquiv.trans (finCongr (pow_one p).symm)
  calc
    _ = ∑ b : ZMod p, powerMatAct p 1 (0 : Fin 1).succ (e b) :=
      (Equiv.sum_comp e (powerMatAct p 1 (0 : Fin 1).succ)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      have hv : (e b).val = b.val := by
        cases p with
        | zero => exact (Fact.out : Nat.Prime 0).ne_zero rfl |>.elim
        | succ p => rfl
      rw [powerMatAct, upperAct]
      apply matrixAct_eq
      simp [powerHeckeAt, upperInt, heckeU, hv]

/-- For determinant p the uniform construction agrees with the existing
prime Hecke operator, including its integral effect on torsion. -/
theorem weightTwoHecke_prime (N p : ℕ) [Fact p.Prime] (hcop : Nat.Coprime N p) :
    weightTwoHecke N p (Fact.out : Nat.Prime p).pos hcop =
      weightTwoHeckePrime N p (by simpa [Int.gcd] using hcop) := by
  apply Representation.Coinvariants.hom_ext
  apply LinearMap.ext
  intro x
  have hZ : Int.gcd (N : ℤ) (p : ℤ) = 1 := by simpa [Int.gcd] using hcop
  change weightTwoHecke N p (Fact.out : Nat.Prime p).pos hcop (cuspQ N x) =
    weightTwoHeckePrime N p hZ (cuspQ N x)
  rw [weightTwoHecke_mk, weightTwoHeckePrime_mk]
  have he : fullHeckeTrace p (Fact.out : Nat.Prime p).pos = primeTrace p := by
    simpa only [pow_one] using (fullTrace_power p 1).trans (powerTrace_one p)
  rw [he]

private theorem powerTrace_zero (p : ℕ) [Fact p.Prime] : powerTrace p 0 = 1 := by
  change (∑ j : Fin 1, ∑ b : Fin (p^j.val), powerMatAct p 0 j b) = _
  rw [Fin.sum_univ_one]
  have h : powerHeckeAt p 0 (0 : Fin 1) 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [powerHeckeAt, upperInt]
  calc
    _ = powerMatAct p 0 (0 : Fin 1) 0 := Fin.sum_univ_one (fun b : Fin 1 => powerMatAct p 0 (0 : Fin 1) b)
    _ = matrixAct ((1 : ℤ) • (1 : Mat2)) (by simp) := matrixAct_eq _ _ (by simpa only [one_smul] using h)
    _ = _ := matrixAct_scalar 1 one_ne_zero

/-- The determinant-one Hecke action is the identity. -/
theorem weightTwoHecke_one (N : ℕ) (h : Nat.Coprime N 1) : weightTwoHecke N 1 (by decide) h = 1 := by
  apply Representation.Coinvariants.hom_ext
  apply LinearMap.ext
  intro x
  change weightTwoHecke N 1 (by decide) h (cuspQ N x) = cuspQ N x
  rw [weightTwoHecke_mk]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he : fullHeckeTrace 1 (by decide) = 1 := by
    simpa only [pow_zero] using (fullTrace_power 2 0).trans (powerTrace_zero 2)
  rw [he, Module.End.one_apply]


/-- The full unramified prime-power recurrence, using the uniform
determinant operator for all four factors. -/
theorem weightTwoHecke_mul_primePower (N p r : ℕ) [Fact p.Prime] (hcop : Nat.Coprime N p) :
    weightTwoHecke N p (Fact.out : Nat.Prime p).pos hcop *
      weightTwoHecke N (p^(r+1)) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _) =
    weightTwoHecke N (p^(r+2)) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _) +
      (p : ℤ) • weightTwoHecke N (p^r) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _) := by
  rw [weightTwoHecke_prime N p hcop]
  exact weightTwoHeckePrime_mul_primePower N p r hcop

/-- For determinant p² the uniform construction agrees with the existing
full prime-square operator. -/
theorem weightTwoHecke_primeSquare (N p : ℕ) [Fact p.Prime] (hcop : Nat.Coprime N p) :
    weightTwoHecke N (p^2) (pow_pos (Fact.out : Nat.Prime p).pos 2) (hcop.pow_right 2) =
      weightTwoHeckePrimeSquare N p (by simpa [Int.gcd] using hcop) := by
  have h := weightTwoHeckePrime_mul_primePower N p 0 hcop
  have hZ : Int.gcd (N : ℤ) (p : ℤ) = 1 := by simpa [Int.gcd] using hcop
  have hh : weightTwoHeckePrime N p hZ ^ 2 =
      weightTwoHecke N (p^2) (pow_pos (Fact.out : Nat.Prime p).pos 2) (hcop.pow_right 2) +
        (p : ℤ) • 1 := by
    simpa only [zero_add, pow_one, pow_zero, weightTwoHecke_prime, weightTwoHecke_one, pow_two] using h
  exact add_right_cancel (hh.symm.trans (weightTwoHeckePrime_sq N p hZ))

end

end TruthMines.Core.NumberTheory.EllipticArithmetic
