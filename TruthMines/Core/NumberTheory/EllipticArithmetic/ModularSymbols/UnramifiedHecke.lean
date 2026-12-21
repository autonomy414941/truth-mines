module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.WeightTwo
public import Mathlib.Algebra.Field.ZMod

/-!
# The unramified Hecke relation on integral weight-two modular symbols

The usual upper-triangular determinant-p and determinant-p² matrices act
on degree-zero divisors on the actual cusps. At a prime not dividing the
level the first family descends by permutation of left cosets. Direct
matrix products and reindexing by base-p digits prove the prime-square
Hecke relation without dropping torsion or assuming a Hecke action.

See Stein, *Modular Forms: A Computational Approach*, “Hecke Operators on
Modular Symbols” and “General Definition of Hecke Operators.”
-/

@[expose] public section

open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

noncomputable section
local notation "P" => PSL(2, ℤ)
private abbrev Gq := GL (Fin 2) ℚ
private abbrev Gr := GL (Fin 2) ℝ
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℤ
private def realOfRat : Gq →* Gr :=
  Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)

private def rationalCuspTranslate (g : Gq) (x : ManinCusps) : ManinCusps :=
  ⟨realOfRat g • x.val, by
    obtain ⟨y, hy⟩ := isCusp_SL2Z_iff.mp x.property
    apply isCusp_SL2Z_iff.mpr
    refine ⟨g • y, ?_⟩
    simpa only [realOfRat, Rat.coe_castHom, hy] using OnePoint.map_smul (Rat.castHom ℝ) g y⟩

private theorem rationalCuspTranslate_mul (g h : Gq) (x : ManinCusps) :
    rationalCuspTranslate (g*h) x = rationalCuspTranslate g (rationalCuspTranslate h x) := by
  apply Subtype.ext
  change realOfRat (g*h) • x.val = realOfRat g • (realOfRat h • x.val)
  rw [map_mul, mul_smul]

private theorem rationalCuspTranslate_one (x : ManinCusps) :
    rationalCuspTranslate 1 x = x := by
  apply Subtype.ext
  change realOfRat 1 • x.val = x.val
  rw [map_one, one_smul]

private theorem realOfRat_integral (g : SL(2, ℤ)) :
    realOfRat (mapGL ℚ g) = mapGL ℝ g := by
  apply Units.ext
  ext i j
  change (((g i j : ℤ) : ℚ) : ℝ) = (g i j : ℝ)
  norm_cast

private theorem rationalCuspTranslate_integral (g : SL(2, ℤ)) (x : ManinCusps) :
    rationalCuspTranslate (mapGL ℚ g) x = maninCuspTranslate (projectiveModularQuotient g) x := by
  apply Subtype.ext
  change realOfRat (mapGL ℚ g) • x.val = _
  rw [realOfRat_integral, maninCuspTranslate_integral_val]

private def rationalDivisorAction (g : Gq) : CuspDivisors →ₗ[ℤ] CuspDivisors :=
  Finsupp.lmapDomain ℤ ℤ (rationalCuspTranslate g)

private theorem rationalDivisorAction_degree (g : Gq) (x : CuspDivisors) :
    cuspDegree (rationalDivisorAction g x) = cuspDegree x := by
  have h : cuspDegree.comp (rationalDivisorAction g) = cuspDegree := by
    apply Finsupp.lhom_ext
    intro c n
    simp [rationalDivisorAction, cuspDegree, Finsupp.linearCombination_single]
  exact LinearMap.congr_fun h x

private def rationalDegreeZeroRep : Representation ℤ Gq CuspDegreeZero where
  toFun g := (rationalDivisorAction g).restrict (fun x hx => by
    change cuspDegree (rationalDivisorAction g x) = 0
    rw [rationalDivisorAction_degree]
    exact hx)
  map_one' := by
    have he : rationalDivisorAction 1 = LinearMap.id := by
      apply Finsupp.lhom_ext
      intro y n
      simp [rationalDivisorAction, rationalCuspTranslate_one]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change rationalDivisorAction 1 x.val = x.val
    rw [he]
    rfl
  map_mul' a b := by
    have he : rationalDivisorAction (a*b) = (rationalDivisorAction a).comp (rationalDivisorAction b) := by
      apply Finsupp.lhom_ext
      intro y n
      simp [rationalDivisorAction, rationalCuspTranslate_mul]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun he x.val

private theorem rationalDegreeZeroRep_integral (Γ : Subgroup P) (a : Γ)
    (z : SL(2, ℤ)) (hz : projectiveModularQuotient z = a.val) :
    rationalDegreeZeroRep (mapGL ℚ z) = cuspDegreeZeroRep Γ a := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change rationalDivisorAction (mapGL ℚ z) x.val = _
  rw [cuspDegreeZeroRep_val]
  have he : rationalCuspTranslate (mapGL ℚ z) = maninCuspTranslate a.val :=
    funext fun c => by rw [rationalCuspTranslate_integral, hz]
  rw [rationalDivisorAction, he]

private abbrev ratMat (A : Mat2) : Matrix (Fin 2) (Fin 2) ℚ :=
  (Int.castRingHom ℚ).mapMatrix A

private def ratGL (A : Mat2) (hA : A.det ≠ 0) : Gq :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (ratMat A) (by
    rw [← RingHom.map_det]
    change ((A.det : ℤ) : ℚ) ≠ 0
    exact_mod_cast hA)

private theorem ratGL_mul (A B : Mat2) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    ratGL (A*B) (by rw [det_mul]; exact mul_ne_zero ha hb) = ratGL A ha * ratGL B hb := by
  apply Units.ext
  change ratMat (A*B) = ratMat A * ratMat B
  exact map_mul _ _ _

private theorem ratGL_integral (g : SL(2, ℤ)) :
    ratGL (g : Mat2) (by rw [det_coe]; norm_num) = mapGL ℚ g := by
  apply Units.ext
  rfl

private def heckeD (p : ℤ) : Mat2 := !![p, 0; 0, 1]
private def heckeU (p b : ℤ) : Mat2 := !![1, b; 0, p]
private def heckeM (p b : ℤ) : Mat2 := !![p, b; 0, p]
private def trans (b : ℤ) : Mat2 := !![1, b; 0, 1]

private theorem heckeD_mul_D (p : ℤ) : heckeD p * heckeD p = heckeD (p^2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [heckeD, Matrix.mul_fin_two, pow_two]

private theorem heckeU_mul_U (p b c : ℤ) :
    heckeU p b * heckeU p c = heckeU (p^2) (c+p*b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [heckeU, Matrix.mul_fin_two, pow_two, mul_comm]

private theorem heckeD_mul_U (p b : ℤ) : heckeD p * heckeU p b = p • trans b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [heckeD, heckeU, trans, Matrix.mul_fin_two, smul_eq_mul]

private theorem heckeU_mul_D (p b : ℤ) : heckeU p b * heckeD p = heckeM p b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [heckeD, heckeU, heckeM, Matrix.mul_fin_two]

private theorem divide_matrix_exact (p : ℤ) (A : Mat2) (h : ∀ i j, p ∣ A i j) :
    ∃ C : Mat2, p • C = A := by
  refine ⟨A.map (fun z => z / p), ?_⟩
  ext i j
  simpa [smul_eq_mul, mul_comm] using Int.ediv_mul_cancel (h i j)

private theorem lowerLeft_div_preserved (N p : ℤ) (A C : Mat2)
    (hcop : Int.gcd N p = 1) (hEq : p • C = A) (hN : N ∣ A 1 0) :
    N ∣ C 1 0 := by
  have hm : p * C 1 0 = A 1 0 := by
    simpa [smul_eq_mul] using congrArg (fun B : Mat2 => B 1 0) hEq
  apply Int.dvd_of_dvd_mul_left_of_gcd_one _ hcop
  rw [mul_comm, hm]
  exact hN

/-- Exact factorization once the two reduced matrices have the same kernel.
The zero-product hypothesis expresses that the image of the second
adjugate lies in the kernel of the first reduced matrix. -/
private theorem exact_hecke_refactor (N p : ℕ) [NeZero p] (A B : Mat2)
    (hA : A.det = (p : ℤ)) (hB : B.det = (p : ℤ))
    (haN : (N : ℤ) ∣ A 1 0) (hbN : (N : ℤ) ∣ B 1 0)
    (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1)
    (hz : (A * B.adjugate).map (Int.castRingHom (ZMod p)) = 0) :
    ∃ g : SL(2, ℤ), g ∈ Gamma0 N ∧ (g : Mat2) * B = A := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hdvd (i j : Fin 2) : (p : ℤ) ∣ (A * B.adjugate) i j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M i j) hz
  obtain ⟨C, hC⟩ := divide_matrix_exact p (A * B.adjugate) hdvd
  have hdet : (p : ℤ)^2 * C.det = (p : ℤ)^2 := by
    calc
      _ = ((p : ℤ) • C).det := by
        simpa only [Fintype.card_fin] using (Matrix.det_smul C (p : ℤ)).symm
      _ = (A * B.adjugate).det := congrArg Matrix.det hC
      _ = _ := by rw [Matrix.det_mul, Matrix.det_adjugate]; simp [hA, hB, pow_two]
  have hdetC : C.det = 1 :=
    mul_left_cancel₀ (pow_ne_zero 2 hp) (hdet.trans (mul_one _).symm)
  have hn : (N : ℤ) ∣ (A * B.adjugate) 1 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    exact dvd_add (dvd_mul_of_dvd_left haN _) (dvd_mul_of_dvd_right (dvd_neg.mpr hbN) _)
  have hpC : (p : ℤ) • (C * B) = (p : ℤ) • A := by
    calc
      _ = ((p : ℤ) • C) * B := by rw [Matrix.smul_mul]
      _ = _ := by rw [hC, mul_assoc, Matrix.adjugate_mul, hB, Matrix.mul_smul, mul_one]
  have hCB : C * B = A := by
    ext i j
    apply mul_left_cancel₀ hp
    simpa [smul_eq_mul] using congrArg (fun M : Mat2 => M i j) hpC
  refine ⟨⟨C, hdetC⟩, Gamma0_mem.mpr ?_, hCB⟩
  change (C 1 0 : ZMod N) = 0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (lowerLeft_div_preserved N p (A*B.adjugate) C hcop hC hn)

private def heckeLabelRelation {K : Type*} [Field K]
    (C : Matrix (Fin 2) (Fin 2) K) : Option K → Prop
  | none => C 0 0 = 0 ∧ C 1 0 = 0
  | some q => q * C 0 0 = C 0 1 ∧ q * C 1 0 = C 1 1

/-- Every nonzero singular matrix has exactly one of the standard Hecke
kernel lines: the first coordinate line or the span of (-q,1). -/
private theorem unique_hecke_kernel {K : Type*} [Field K]
    (C : Matrix (Fin 2) (Fin 2) K) (hC : C ≠ 0) (hd : C.det = 0) :
    ∃! b : Option K, heckeLabelRelation C b := by
  have he : C 0 0 * C 1 1 = C 0 1 * C 1 0 :=
    sub_eq_zero.mp (by simpa [Matrix.det_fin_two] using hd)
  by_cases ha : C 0 0 = 0
  · by_cases hc : C 1 0 = 0
    · refine ⟨none, ⟨ha, hc⟩, ?_⟩
      rintro (_ | q) hq
      · rfl
      · exfalso
        obtain ⟨hb, hd'⟩ := hq
        have hb0 : C 0 1 = 0 := by simpa [ha] using hb.symm
        have hd0 : C 1 1 = 0 := by simpa [hc] using hd'.symm
        apply hC
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ha, hc, hb0, hd0]
    · let q := C 1 1 / C 1 0
      have hb : C 0 1 = 0 := (mul_eq_zero.mp (by simpa [ha] using he.symm)).resolve_right hc
      have hq : heckeLabelRelation C (some q) :=
        ⟨by simp [ha, hb], div_mul_cancel₀ _ hc⟩
      refine ⟨some q, hq, ?_⟩
      rintro (_ | t) ht
      · exact (hc ht.2).elim
      · exact congrArg some (mul_right_cancel₀ hc (ht.2.trans hq.2.symm))
  · let q := C 0 1 / C 0 0
    have hq0 : q * C 0 0 = C 0 1 := div_mul_cancel₀ _ ha
    have hq1 : q * C 1 0 = C 1 1 := by
      calc
        _ = (C 0 1 * C 1 0) / C 0 0 := by simp [q, div_eq_mul_inv, mul_right_comm]
        _ = _ := (div_eq_iff ha).2 (by simpa [mul_comm] using he.symm)
    refine ⟨some q, ⟨hq0, hq1⟩, ?_⟩
    rintro (_ | t) ht
    · exact (ha ht.1).elim
    · exact congrArg some (mul_right_cancel₀ ha (ht.1.trans hq0.symm))

private def heckeAt (p : ℕ) : Option (ZMod p) → Mat2
  | none => heckeD p
  | some b => heckeU p b.val

private theorem heckeAt_det (p : ℕ) (i : Option (ZMod p)) :
    (heckeAt p i).det = (p : ℤ) := by
  cases i <;> simp [heckeAt, heckeD, heckeU, Matrix.det_fin_two]

private theorem heckeAt_reduce_nonzero (p : ℕ) [Fact p.Prime] (i : Option (ZMod p)) :
    (heckeAt p i).map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  cases i
  · have hc := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 1 1) h
    simp [heckeAt, heckeD] at hc
  · have hc := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 0 0) h
    simp [heckeAt, heckeU] at hc

private theorem hecke_label_product_zero (p : ℕ) [Fact p.Prime]
    (C : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Option (ZMod p)) (hi : heckeLabelRelation C i) :
    C * ((heckeAt p i).adjugate.map (Int.castRingHom (ZMod p))) = 0 := by
  cases i with
  | none =>
    obtain ⟨h0, h1⟩ := hi
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [heckeAt, heckeD, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
  | some b =>
    obtain ⟨h0, h1⟩ := hi
    have h0' : C 0 0 * b = C 0 1 := by simpa [mul_comm] using h0
    have h1' : C 1 0 * b = C 1 1 := by simpa [mul_comm] using h1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [heckeAt, heckeU, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h0', h1']

/-- Right multiplication by a level matrix preserves the family of
left cosets of the usual determinant-p Hecke matrices. -/
private theorem heckeAt_refactor (N p : ℕ) [Fact p.Prime] (i : Option (ZMod p))
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1) :
    ∃ j : Option (ZMod p), ∃ g : SL(2, ℤ), g ∈ Gamma0 N ∧
      (g : Mat2) * heckeAt p j = heckeAt p i * (γ : Mat2) := by
  let A := heckeAt p i * (γ : Mat2)
  let R := Int.castRingHom (ZMod p)
  let C := A.map R
  have hdetA : A.det = (p : ℤ) := by
    change (heckeAt p i * (γ : Mat2)).det = _
    rw [Matrix.det_mul, heckeAt_det, Matrix.SpecialLinearGroup.det_coe, mul_one]
  have hdetC : C.det = 0 := by
    change (R.mapMatrix A).det = 0
    rw [← RingHom.map_det, hdetA]
    simp [R]
  have hC : C ≠ 0 := by
    intro hc
    have hγinv : (γ : Mat2) * ((γ⁻¹ : SL(2, ℤ)) : Mat2) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
      rfl
    have ha : A * ((γ⁻¹ : SL(2, ℤ)) : Mat2) = heckeAt p i := by
      change (heckeAt p i * (γ : Mat2)) * _ = _
      rw [mul_assoc, hγinv, mul_one]
    have ha0 : (A * ((γ⁻¹ : SL(2, ℤ)) : Mat2)).map R = 0 := by
      rw [Matrix.map_mul, (show A.map R = 0 from hc), zero_mul]
    rw [ha] at ha0
    exact heckeAt_reduce_nonzero p i ha0
  have hγdvd : (N : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have haN : (N : ℤ) ∣ A 1 0 := by
    cases i with
    | none => simpa [A, heckeAt, heckeD, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hγdvd
    | some b =>
      simpa [A, heckeAt, heckeU, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
        dvd_mul_of_dvd_right hγdvd (p : ℤ)
  obtain ⟨j, hj, _⟩ := unique_hecke_kernel C hC hdetC
  have hjN : (N : ℤ) ∣ (heckeAt p j) 1 0 := by cases j <;> simp [heckeAt, heckeD, heckeU]
  have hz : (A * (heckeAt p j).adjugate).map R = 0 := by
    rw [Matrix.map_mul]
    exact hecke_label_product_zero p C j hj
  exact ⟨j, exact_hecke_refactor N p A (heckeAt p j) hdetA (heckeAt_det p j) haN hjN hcop hz⟩

private theorem label_mul_left {K : Type*} [Field K]
    (A C : Matrix (Fin 2) (Fin 2) K) (i : Option K)
    (hi : heckeLabelRelation C i) : heckeLabelRelation (A*C) i := by
  cases i with
  | none =>
    obtain ⟨h0, h1⟩ := hi
    change (A*C) 0 0 = 0 ∧ (A*C) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
  | some b =>
    obtain ⟨h0, h1⟩ := hi
    change b * (A*C) 0 0 = (A*C) 0 1 ∧ b * (A*C) 1 0 = (A*C) 1 1
    have h (i : Fin 2) : b * (A*C) i 0 = (A*C) i 1 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      calc
        _ = A i 0 * (b * C 0 0) + A i 1 * (b * C 1 0) := by ring
        _ = _ := by rw [h0, h1]
    exact ⟨h 0, h 1⟩

private theorem heckeAt_own_label (p : ℕ) [Fact p.Prime] (i : Option (ZMod p)) :
    heckeLabelRelation ((heckeAt p i).map (Int.castRingHom (ZMod p))) i := by
  cases i
  · simp [heckeLabelRelation, heckeAt, heckeD]
  · simp [heckeLabelRelation, heckeAt, heckeU]

private theorem heckeAt_coset_unique (p : ℕ) [Fact p.Prime] (i j : Option (ZMod p))
    (g : SL(2, ℤ)) (h : (g : Mat2) * heckeAt p i = heckeAt p j) : i = j := by
  let R := Int.castRingHom (ZMod p)
  have hdet : (R.mapMatrix (heckeAt p j)).det = 0 := by
    rw [← RingHom.map_det, heckeAt_det]
    simp [R]
  have hnz : (heckeAt p j).map R ≠ 0 := heckeAt_reduce_nonzero p j
  have hi : heckeLabelRelation ((heckeAt p j).map R) i := by
    rw [← h, Matrix.map_mul]
    exact label_mul_left _ _ i (heckeAt_own_label p i)
  obtain ⟨k, _, hk⟩ := unique_hecke_kernel ((heckeAt p j).map R) hnz hdet
  exact (hk i hi).trans (hk j (heckeAt_own_label p j)).symm

private noncomputable def heckeIndex (N p : ℕ) [Fact p.Prime]
    (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1) (a : Gamma0 N) (i : Option (ZMod p)) :
    Option (ZMod p) :=
  (heckeAt_refactor N p i a.val a.property hcop).choose

private theorem heckeIndex_inv (N p : ℕ) [Fact p.Prime]
    (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1) (a : Gamma0 N) (i : Option (ZMod p)) :
    heckeIndex N p hcop a⁻¹ (heckeIndex N p hcop a i) = i := by
  let j := heckeIndex N p hcop a i
  let k := heckeIndex N p hcop a⁻¹ j
  have h1 := (heckeAt_refactor N p i a.val a.property hcop).choose_spec
  have h2 := (heckeAt_refactor N p j (a⁻¹).val (a⁻¹).property hcop).choose_spec
  obtain ⟨g, _, hg⟩ := h1
  obtain ⟨h, _, hh⟩ := h2
  change (g : Mat2) * heckeAt p j = heckeAt p i * (a.val : Mat2) at hg
  change (h : Mat2) * heckeAt p k = heckeAt p j * ((a.val⁻¹ : SL(2, ℤ)) : Mat2) at hh
  apply heckeAt_coset_unique p k i (g*h)
  rw [Matrix.SpecialLinearGroup.coe_mul, mul_assoc, hh, ← mul_assoc, hg, mul_assoc,
    ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, mul_one]

/-- Right multiplication at an unramified prime permutes the standard
determinant-p left coset representatives. -/
private noncomputable def heckeIndexPerm (N p : ℕ) [Fact p.Prime]
    (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1) (a : Gamma0 N) : Equiv.Perm (Option (ZMod p)) where
  toFun := heckeIndex N p hcop a
  invFun := heckeIndex N p hcop a⁻¹
  left_inv := heckeIndex_inv N p hcop a
  right_inv x := by simpa only [inv_inv] using heckeIndex_inv N p hcop a⁻¹ x

open scoped BigOperators

private def matrixAct (A : Mat2) (hA : A.det ≠ 0) : Module.End ℤ CuspDegreeZero :=
  rationalDegreeZeroRep (ratGL A hA)

private theorem matrixAct_mul (A B : Mat2) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    matrixAct (A*B) (by rw [det_mul]; exact mul_ne_zero ha hb) =
      matrixAct A ha * matrixAct B hb := by
  simp only [matrixAct, ratGL_mul A B ha hb, map_mul]

private theorem matrixAct_eq {A B : Mat2} (ha : A.det ≠ 0) (hb : B.det ≠ 0) (h : A = B) :
    matrixAct A ha = matrixAct B hb := by
  subst B
  rfl

private theorem matrixAct_integral (Γ : Subgroup P) (a : Γ)
    (z : SL(2, ℤ)) (hz : projectiveModularQuotient z = a.val) :
    matrixAct (z : Mat2) (by rw [det_coe]; norm_num) = cuspDegreeZeroRep Γ a := by
  rw [matrixAct, ratGL_integral]
  exact rationalDegreeZeroRep_integral Γ a z hz

private def cuspQ (N : ℕ) : CuspDegreeZero →ₗ[ℤ] WeightTwoSymbols (Gamma0Projective N) :=
  Representation.Coinvariants.mk (cuspDegreeZeroRep (Gamma0Projective N))

private theorem heckeAt_det_ne_zero (p : ℕ) [Fact p.Prime] (i : Option (ZMod p)) :
    (heckeAt p i).det ≠ 0 := by
  rw [heckeAt_det]
  exact_mod_cast (Fact.out : Nat.Prime p).ne_zero

private def primeMatAct (p : ℕ) [Fact p.Prime] (i : Option (ZMod p)) :
    Module.End ℤ CuspDegreeZero := matrixAct (heckeAt p i) (heckeAt_det_ne_zero p i)

private def primeTrace (p : ℕ) [Fact p.Prime] : Module.End ℤ CuspDegreeZero :=
  ∑ i, primeMatAct p i

private theorem primeTrace_comp_integral (N p : ℕ) [Fact p.Prime]
    (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1) (a : Gamma0Projective N) :
    (cuspQ N ∘ₗ primeTrace p) ∘ₗ cuspDegreeZeroRep (Gamma0Projective N) a =
      cuspQ N ∘ₗ primeTrace p := by
  obtain ⟨z, hzΓ, hz⟩ := Subgroup.mem_map.mp a.property
  let zΓ : Gamma0 N := ⟨z, hzΓ⟩
  let σ := heckeIndexPerm N p hcop zΓ
  have h (i : Option (ZMod p)) (x : CuspDegreeZero) :
      cuspQ N (primeMatAct p i (cuspDegreeZeroRep (Gamma0Projective N) a x)) =
        cuspQ N (primeMatAct p (σ i) x) := by
    obtain ⟨g, hgΓ, hfact⟩ := (heckeAt_refactor N p i z hzΓ hcop).choose_spec
    let a' : Gamma0Projective N := ⟨projectiveModularQuotient g, ⟨g, hgΓ, rfl⟩⟩
    have hf : (g : Mat2)*heckeAt p (σ i) = heckeAt p i*(z : Mat2) := hfact
    have hlin : primeMatAct p i * cuspDegreeZeroRep (Gamma0Projective N) a =
        cuspDegreeZeroRep (Gamma0Projective N) a' * primeMatAct p (σ i) := by
      unfold primeMatAct
      rw [← matrixAct_integral _ a z hz, ← matrixAct_integral _ a' g rfl,
        ← matrixAct_mul, ← matrixAct_mul]
      exact matrixAct_eq _ _ hf.symm
    have hx := LinearMap.congr_fun hlin x
    change primeMatAct p i (cuspDegreeZeroRep (Gamma0Projective N) a x) =
      cuspDegreeZeroRep (Gamma0Projective N) a' (primeMatAct p (σ i) x) at hx
    rw [hx]
    exact Representation.Coinvariants.mk_self_apply _ _ _
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, primeTrace, LinearMap.sum_apply, map_sum]
  calc
    _ = ∑ i, cuspQ N (primeMatAct p (σ i) x) := Finset.sum_congr rfl fun i _ => h i x
    _ = _ := Equiv.sum_comp σ (fun i => cuspQ N (primeMatAct p i x))

/-- The unramified Hecke endomorphism on integral weight-two modular symbols. -/
@[no_expose] def weightTwoHeckePrime (N p : ℕ) [Fact p.Prime]
    (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1) : Module.End ℤ (WeightTwoSymbols (Gamma0Projective N)) :=
  Representation.Coinvariants.lift (cuspDegreeZeroRep (Gamma0Projective N))
    (cuspQ N ∘ₗ primeTrace p) (primeTrace_comp_integral N p hcop)

private theorem weightTwoHeckePrime_mk (N p : ℕ) [Fact p.Prime]
    (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1) (x : CuspDegreeZero) :
    weightTwoHeckePrime N p hcop (cuspQ N x) = cuspQ N (primeTrace p x) := rfl

private theorem det_smul_nonzero (a : ℤ) (A : Mat2) (ha : a ≠ 0) (hA : A.det ≠ 0) :
    (a • A).det ≠ 0 := by
  rw [det_smul]
  exact mul_ne_zero (pow_ne_zero _ ha) hA

private theorem scalar_real_entry (b : ℤ) (h : (b • (1 : Mat2)).det ≠ 0) (i j : Fin 2) :
    (realOfRat (ratGL (b • (1 : Mat2)) h)) i j = (b : ℝ) * (if i = j then 1 else 0) := by
  change ((((b • (1 : Mat2)) i j : ℤ) : ℚ) : ℝ) = _
  by_cases hij : i = j <;> simp [Matrix.smul_apply, hij]

private theorem matrixAct_scalar (b : ℤ) (hb : b ≠ 0) :
    matrixAct (b • (1 : Mat2)) (det_smul_nonzero b 1 hb (by simp)) = 1 := by
  let hdet := det_smul_nonzero b (1 : Mat2) hb (by simp)
  have hfix (x : ManinCusps) :
      rationalCuspTranslate (ratGL (b • (1 : Mat2)) hdet) x = x := by
    apply Subtype.ext
    change realOfRat (ratGL (b • (1 : Mat2)) hdet) • x.val = x.val
    generalize x.val = y
    cases y with
    | infty =>
      apply OnePoint.smul_infty_eq_self_iff.mpr
      rw [scalar_real_entry b hdet]
      norm_num
    | coe y =>
      rw [OnePoint.smul_some_eq_ite]
      have hr : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      simp only [scalar_real_entry b hdet]
      norm_num [hr, mul_div_cancel_left₀]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change Finsupp.lmapDomain ℤ ℤ (rationalCuspTranslate (ratGL (b • (1 : Mat2)) hdet)) x.val = x.val
  have hfun : rationalCuspTranslate (ratGL (b • (1 : Mat2)) hdet) = id := funext hfix
  rw [hfun]
  simp

private theorem matrixAct_scale (b : ℤ) (A : Mat2) (hb : b ≠ 0) (hA : A.det ≠ 0) :
    matrixAct (b • A) (det_smul_nonzero b A hb hA) = matrixAct A hA := by
  calc
    _ = matrixAct ((b • (1 : Mat2))*A)
      (by rw [det_mul]; exact mul_ne_zero (det_smul_nonzero b 1 hb (by simp)) hA) :=
        matrixAct_eq _ _ (by rw [Matrix.smul_mul, one_mul])
    _ = _ := by
      rw [matrixAct_mul _ A (det_smul_nonzero b 1 hb (by simp)) hA, matrixAct_scalar b hb, one_mul]

private def translSL (b : ℤ) : SL(2, ℤ) := ⟨trans b, by simp [trans, det_fin_two]⟩

private theorem translSL_mem (N : ℕ) (b : ℤ) : translSL b ∈ Gamma0 N := by
  apply Gamma0_mem.mpr
  change ((trans b) 1 0 : ZMod N) = 0
  simp [trans]

private def translAct (b : ℤ) : Module.End ℤ CuspDegreeZero :=
  matrixAct (trans b) (by simp [trans, det_fin_two])

private theorem cuspQ_translAct (N : ℕ) (b : ℤ) (x : CuspDegreeZero) :
    cuspQ N (translAct b x) = cuspQ N x := by
  let a : Gamma0Projective N :=
    ⟨projectiveModularQuotient (translSL b), ⟨translSL b, translSL_mem N b, rfl⟩⟩
  have he : translAct b = cuspDegreeZeroRep (Gamma0Projective N) a :=
    matrixAct_integral _ a (translSL b) rfl
  rw [he]
  exact Representation.Coinvariants.mk_self_apply _ _ _

private theorem heckeD_det (p : ℤ) : (heckeD p).det = p := by simp [heckeD, det_fin_two]
private theorem heckeU_det (p b : ℤ) : (heckeU p b).det = p := by simp [heckeU, det_fin_two]
private theorem heckeM_det (p b : ℤ) : (heckeM p b).det = p^2 := by
  simp [heckeM, det_fin_two, pow_two]

private theorem prime_cast_ne_zero (p : ℕ) [Fact p.Prime] : (p : ℤ) ≠ 0 := by
  exact_mod_cast (Fact.out : Nat.Prime p).ne_zero

private def diagAct (p : ℕ) [Fact p.Prime] : Module.End ℤ CuspDegreeZero :=
  matrixAct (heckeD p) (by rw [heckeD_det]; exact prime_cast_ne_zero p)

private def upperAct (p : ℕ) [Fact p.Prime] (b : ZMod p) : Module.End ℤ CuspDegreeZero :=
  matrixAct (heckeU p b.val) (by rw [heckeU_det]; exact prime_cast_ne_zero p)

private def squareDiagAct (p : ℕ) [Fact p.Prime] : Module.End ℤ CuspDegreeZero :=
  matrixAct (heckeD ((p : ℤ)^2)) (by rw [heckeD_det]; exact pow_ne_zero _ (prime_cast_ne_zero p))

private def middleAct (p : ℕ) [Fact p.Prime] (b : ZMod p) : Module.End ℤ CuspDegreeZero :=
  matrixAct (heckeM p b.val) (by rw [heckeM_det]; exact pow_ne_zero _ (prime_cast_ne_zero p))

private def squareUpperAct (p : ℕ) [Fact p.Prime] (b : Fin (p*p)) : Module.End ℤ CuspDegreeZero :=
  matrixAct (heckeU ((p : ℤ)^2) b.val) (by
    rw [heckeU_det]
    exact pow_ne_zero _ (prime_cast_ne_zero p))

private def primeSquareTrace (p : ℕ) [Fact p.Prime] : Module.End ℤ CuspDegreeZero :=
  squareDiagAct p + (∑ b, middleAct p b) + ∑ b, squareUpperAct p b

private def digitEquiv (p : ℕ) [NeZero p] : ZMod p × ZMod p ≃ Fin (p*p) :=
  (Equiv.prodCongr (ZMod.finEquiv p).symm.toEquiv (ZMod.finEquiv p).symm.toEquiv).trans
    finProdFinEquiv

private theorem digitEquiv_val (p : ℕ) [NeZero p] (b c : ZMod p) :
    (digitEquiv p (b,c)).val = c.val + p*b.val := by
  cases p with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ p => rfl

private theorem primeTrace_split (p : ℕ) [Fact p.Prime] :
    primeTrace p = diagAct p + ∑ b, upperAct p b := by
  rw [primeTrace, Fintype.sum_option]
  rfl

private theorem diagAct_mul_diagAct (p : ℕ) [Fact p.Prime] :
    diagAct p * diagAct p = squareDiagAct p := by
  rw [diagAct, ← matrixAct_mul]
  exact matrixAct_eq _ _ (heckeD_mul_D p)

private theorem upperAct_mul_diagAct (p : ℕ) [Fact p.Prime] (b : ZMod p) :
    upperAct p b * diagAct p = middleAct p b := by
  rw [upperAct, diagAct, ← matrixAct_mul]
  exact matrixAct_eq _ _ (heckeU_mul_D p b.val)

private theorem diagAct_mul_upperAct (p : ℕ) [Fact p.Prime] (b : ZMod p) :
    diagAct p * upperAct p b = translAct b.val := by
  rw [diagAct, upperAct, ← matrixAct_mul]
  calc
    _ = matrixAct ((p : ℤ) • trans b.val) (det_smul_nonzero p _
          (prime_cast_ne_zero p) (by simp [trans, det_fin_two])) :=
        matrixAct_eq _ _ (heckeD_mul_U p b.val)
    _ = _ := matrixAct_scale p _ (prime_cast_ne_zero p) _

private theorem upperAct_mul_upperAct (p : ℕ) [Fact p.Prime] (b c : ZMod p) :
    upperAct p b * upperAct p c = squareUpperAct p (digitEquiv p (b,c)) := by
  rw [upperAct, upperAct, ← matrixAct_mul, squareUpperAct]
  apply matrixAct_eq
  rw [heckeU_mul_U, digitEquiv_val]
  push_cast
  rfl

private theorem square_product_on_divisors (p : ℕ) [Fact p.Prime] :
    primeTrace p * primeTrace p = primeSquareTrace p + ∑ b : ZMod p, translAct b.val := by
  have hsum : (∑ b : ZMod p, ∑ c : ZMod p, squareUpperAct p (digitEquiv p (b,c))) =
      ∑ i, squareUpperAct p i := by
    calc
      _ = ∑ q : ZMod p × ZMod p, squareUpperAct p (digitEquiv p q) :=
        (Fintype.sum_prod_type (fun q : ZMod p × ZMod p => squareUpperAct p (digitEquiv p q))).symm
      _ = _ := Equiv.sum_comp (digitEquiv p) (squareUpperAct p)
  have hswap : (∑ c : ZMod p, ∑ b : ZMod p, squareUpperAct p (digitEquiv p (b,c))) =
      ∑ b : ZMod p, ∑ c : ZMod p, squareUpperAct p (digitEquiv p (b,c)) := Finset.sum_comm
  rw [primeTrace_split, primeSquareTrace]
  simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, diagAct_mul_diagAct,
    upperAct_mul_diagAct, diagAct_mul_upperAct, upperAct_mul_upperAct, Finset.sum_add_distrib, hswap, hsum]
  abel

private theorem cuspQ_sum_translAct (N p : ℕ) [Fact p.Prime] (x : CuspDegreeZero) :
    cuspQ N ((∑ b : ZMod p, translAct b.val) x) = (p : ℤ) • cuspQ N x := by
  simp [LinearMap.sum_apply, map_sum, cuspQ_translAct, ZMod.card]

private theorem cuspQ_primeSquareTrace (N p : ℕ) [Fact p.Prime]
    (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1) (x : CuspDegreeZero) :
    cuspQ N (primeSquareTrace p x) =
      weightTwoHeckePrime N p hcop (weightTwoHeckePrime N p hcop (cuspQ N x)) -
        (p : ℤ) • cuspQ N x := by
  rw [weightTwoHeckePrime_mk, weightTwoHeckePrime_mk]
  change _ = cuspQ N ((primeTrace p * primeTrace p) x) - _
  rw [square_product_on_divisors, LinearMap.add_apply, map_add, cuspQ_sum_translAct, add_sub_cancel_right]

private theorem primeSquareTrace_comp_integral (N p : ℕ) [Fact p.Prime]
    (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1) (a : Gamma0Projective N) :
    (cuspQ N ∘ₗ primeSquareTrace p) ∘ₗ cuspDegreeZeroRep (Gamma0Projective N) a =
      cuspQ N ∘ₗ primeSquareTrace p := by
  apply LinearMap.ext
  intro x
  change cuspQ N (primeSquareTrace p (cuspDegreeZeroRep (Gamma0Projective N) a x)) =
    cuspQ N (primeSquareTrace p x)
  rw [cuspQ_primeSquareTrace N p hcop, cuspQ_primeSquareTrace N p hcop]
  have hq : cuspQ N (cuspDegreeZeroRep (Gamma0Projective N) a x) = cuspQ N x :=
    Representation.Coinvariants.mk_self_apply _ _ _
  rw [hq]

/-- The classical determinant-p² Hecke endomorphism on weight-two symbols. -/
@[no_expose] def weightTwoHeckePrimeSquare (N p : ℕ) [Fact p.Prime]
    (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1) : Module.End ℤ (WeightTwoSymbols (Gamma0Projective N)) :=
  Representation.Coinvariants.lift (cuspDegreeZeroRep (Gamma0Projective N))
    (cuspQ N ∘ₗ primeSquareTrace p) (primeSquareTrace_comp_integral N p hcop)

private theorem weightTwoHeckePrimeSquare_mk (N p : ℕ) [Fact p.Prime]
    (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1) (x : CuspDegreeZero) :
    weightTwoHeckePrimeSquare N p hcop (cuspQ N x) = cuspQ N (primeSquareTrace p x) := rfl

/-- At an unramified prime, the classical Hecke relation (T_p^2=T_{p^2}+p,mathrm{id})
holds on the integral weight-two modular symbols at level N. -/
theorem weightTwoHeckePrime_sq (N p : ℕ) [Fact p.Prime]
    (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1) :
    (weightTwoHeckePrime N p hcop)^2 = weightTwoHeckePrimeSquare N p hcop + (p : ℤ) • 1 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective
    (cuspDegreeZeroRep (Gamma0Projective N)) y
  change weightTwoHeckePrime N p hcop (weightTwoHeckePrime N p hcop (cuspQ N x)) =
    weightTwoHeckePrimeSquare N p hcop (cuspQ N x) + (p : ℤ) • cuspQ N x
  rw [weightTwoHeckePrimeSquare_mk, cuspQ_primeSquareTrace N p hcop, sub_add_cancel]

private theorem rationalDegreeZeroRep_edge (g : Gq) (x y : ManinCusps) :
    rationalDegreeZeroRep g (cuspDivisorFromInfty y - cuspDivisorFromInfty x) =
      cuspDivisorFromInfty (rationalCuspTranslate g y) -
        cuspDivisorFromInfty (rationalCuspTranslate g x) := by
  apply Subtype.ext
  change rationalDivisorAction g ((cuspDivisorFromInfty y).val - (cuspDivisorFromInfty x).val) =
    (cuspDivisorFromInfty (rationalCuspTranslate g y)).val -
      (cuspDivisorFromInfty (rationalCuspTranslate g x)).val
  simp only [cuspDivisorFromInfty_val]
  rw [map_sub, map_sub, map_sub]
  simp only [rationalDivisorAction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  abel

/-- The cusp action of the standard prime Hecke representatives: the matrix
diag(p,1) at none, and with rows (1,b),(0,p) at some b. -/
@[no_expose] def primeHeckeCusp (p : ℕ) [Fact p.Prime] (i : Option (ZMod p)) (x : ManinCusps) :
    ManinCusps := rationalCuspTranslate (ratGL (heckeAt p i) (heckeAt_det_ne_zero p i)) x

/-- The cusp action of the standard determinant-p² representatives. The labels
are diag(p²,1), the p middle matrices with diagonals (p,p), and the p² upper
matrices with diagonals (1,p²). -/
@[no_expose] def primeSquareHeckeCusp (p : ℕ) [Fact p.Prime]
    (i : Option (ZMod p ⊕ Fin (p*p))) (x : ManinCusps) : ManinCusps :=
  match i with
  | none => rationalCuspTranslate (ratGL (heckeD ((p : ℤ)^2))
      (by rw [heckeD_det]; exact pow_ne_zero _ (prime_cast_ne_zero p))) x
  | some (.inl b) => rationalCuspTranslate (ratGL (heckeM p b.val)
      (by rw [heckeM_det]; exact pow_ne_zero _ (prime_cast_ne_zero p))) x
  | some (.inr b) => rationalCuspTranslate (ratGL (heckeU ((p : ℤ)^2) b.val)
      (by rw [heckeU_det]; exact pow_ne_zero _ (prime_cast_ne_zero p))) x

/-- The prime Hecke endomorphism acts by the classical sum on every oriented
cusp edge, not only on unimodular edges. -/
theorem weightTwoHeckePrime_edge (N p : ℕ) [Fact p.Prime]
    (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1) (x y : ManinCusps) :
    weightTwoHeckePrime N p hcop (weightTwoCuspEdge N x y) =
      ∑ i, weightTwoCuspEdge N (primeHeckeCusp p i x) (primeHeckeCusp p i y) := by
  change weightTwoHeckePrime N p hcop (cuspQ N (cuspDivisorFromInfty y - cuspDivisorFromInfty x)) = _
  rw [weightTwoHeckePrime_mk]
  simp only [primeTrace, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change cuspQ N (rationalDegreeZeroRep (ratGL (heckeAt p i) (heckeAt_det_ne_zero p i))
      (cuspDivisorFromInfty y - cuspDivisorFromInfty x)) = _
  rw [rationalDegreeZeroRep_edge]
  rfl

/-- The prime-square Hecke endomorphism acts by all three families of
determinant-p² representatives. -/
theorem weightTwoHeckePrimeSquare_edge (N p : ℕ) [Fact p.Prime]
    (hcop : Int.gcd (N : ℤ) (p : ℤ) = 1) (x y : ManinCusps) :
    weightTwoHeckePrimeSquare N p hcop (weightTwoCuspEdge N x y) =
      ∑ i, weightTwoCuspEdge N (primeSquareHeckeCusp p i x) (primeSquareHeckeCusp p i y) := by
  change weightTwoHeckePrimeSquare N p hcop (cuspQ N (cuspDivisorFromInfty y - cuspDivisorFromInfty x)) = _
  rw [weightTwoHeckePrimeSquare_mk]
  simp only [primeSquareTrace, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum,
    Fintype.sum_option, Fintype.sum_sum_type]
  have hd : cuspQ N (squareDiagAct p (cuspDivisorFromInfty y - cuspDivisorFromInfty x)) =
      weightTwoCuspEdge N (primeSquareHeckeCusp p none x) (primeSquareHeckeCusp p none y) := by
    unfold squareDiagAct matrixAct
    rw [rationalDegreeZeroRep_edge]
    rfl
  have hm (i : ZMod p) :
      cuspQ N (middleAct p i (cuspDivisorFromInfty y - cuspDivisorFromInfty x)) =
      weightTwoCuspEdge N (primeSquareHeckeCusp p (some (.inl i)) x)
        (primeSquareHeckeCusp p (some (.inl i)) y) := by
    unfold middleAct matrixAct
    rw [rationalDegreeZeroRep_edge]
    rfl
  have hu (i : Fin (p*p)) :
      cuspQ N (squareUpperAct p i (cuspDivisorFromInfty y - cuspDivisorFromInfty x)) =
      weightTwoCuspEdge N (primeSquareHeckeCusp p (some (.inr i)) x)
        (primeSquareHeckeCusp p (some (.inr i)) y) := by
    unfold squareUpperAct matrixAct
    rw [rationalDegreeZeroRep_edge]
    rfl
  simp only [hd, hm, hu, add_assoc]

private theorem realOfRat_ratGL_entry (A : Mat2) (hA : A.det ≠ 0) (i j : Fin 2) :
    realOfRat (ratGL A hA) i j = (A i j : ℝ) := by
  change (((A i j : ℤ) : ℚ) : ℝ) = (A i j : ℝ)
  norm_cast

private theorem upperCusp_val (a b d : ℤ) (hd : d ≠ 0)
    (hA : (!![a, b; 0, d] : Mat2).det ≠ 0) (x : ManinCusps) :
    (rationalCuspTranslate (ratGL !![a, b; 0, d] hA) x).val =
      OnePoint.map (fun z : ℝ => ((a : ℝ) * z + b) / d) x.val := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  change realOfRat (ratGL _ hA) • x.val = _
  cases x.val with
  | infty => simp [OnePoint.smul_infty_eq_self_iff, realOfRat_ratGL_entry]
  | coe z => simp [OnePoint.smul_some_eq_ite, realOfRat_ratGL_entry, hdR]

/-- The prime representatives act by affine maps on the finite cusp values
and fix infinity. -/
theorem primeHeckeCusp_val (p : ℕ) [Fact p.Prime] (i : Option (ZMod p)) (x : ManinCusps) :
    (primeHeckeCusp p i x).val =
      OnePoint.map (fun z : ℝ => match i with | none => p * z | some b => (z + b.val) / p) x.val := by
  cases i with
  | none =>
    simpa [primeHeckeCusp, heckeAt, heckeD] using
      upperCusp_val p 0 1 one_ne_zero (heckeAt_det_ne_zero p none) x
  | some b =>
    simpa [primeHeckeCusp, heckeAt, heckeU] using
      upperCusp_val 1 b.val p (prime_cast_ne_zero p) (heckeAt_det_ne_zero p (some b)) x

/-- The three determinant-p² families act by the indicated affine maps,
including the identity for the middle representative with zero upper entry. -/
theorem primeSquareHeckeCusp_val (p : ℕ) [Fact p.Prime]
    (i : Option (ZMod p ⊕ Fin (p*p))) (x : ManinCusps) :
    (primeSquareHeckeCusp p i x).val =
      OnePoint.map (fun z : ℝ => match i with
        | none => (p : ℝ)^2 * z
        | some (.inl b) => ((p : ℝ) * z + b.val) / p
        | some (.inr b) => (z + b.val) / (p : ℝ)^2) x.val := by
  rcases i with _ | (b | b)
  · refine (upperCusp_val ((p : ℤ)^2) 0 1 one_ne_zero
      (by simp [Matrix.det_fin_two, (Fact.out : Nat.Prime p).ne_zero]) x).trans ?_
    exact congrArg (fun f : ℝ → ℝ => OnePoint.map f x.val) (funext fun z => by push_cast; ring)
  · simpa [primeSquareHeckeCusp, heckeM] using
      upperCusp_val p b.val p (prime_cast_ne_zero p)
        (by simp [Matrix.det_fin_two, (Fact.out : Nat.Prime p).ne_zero]) x
  · simpa [primeSquareHeckeCusp, heckeU] using
      upperCusp_val 1 b.val ((p : ℤ)^2) (pow_ne_zero _ (prime_cast_ne_zero p))
        (by simp [Matrix.det_fin_two, (Fact.out : Nat.Prime p).ne_zero]) x

end

end TruthMines.Core.NumberTheory.EllipticArithmetic
