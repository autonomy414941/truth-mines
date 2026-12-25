module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.WeightTwo

/-!
# Matrix actions for integral Hecke operators

The rational projective action on actual parabolic cusps of the modular
group induces a linear action on degree-zero cusp divisors. Its restriction
to integral determinant-one matrices is the existing cusp representation.
This module provides shared linear and affine-map formulas, without
introducing another cusp or modular-symbol type.
-/

@[expose] public section

open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.HeckeMatrix

noncomputable section

local notation "P" => PSL(2, ℤ)

abbrev Gq := GL (Fin 2) ℚ
private abbrev Gr := GL (Fin 2) ℝ
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℤ
private def realOfRat : Gq →* Gr :=
  Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)

@[no_expose] def rationalCuspTranslate (g : Gq) (x : ManinCusps) : ManinCusps :=
  ⟨realOfRat g • x.val, by
    obtain ⟨y, hy⟩ := isCusp_SL2Z_iff.mp x.property
    apply isCusp_SL2Z_iff.mpr
    refine ⟨g • y, ?_⟩
    simpa only [realOfRat, Rat.coe_castHom, hy] using OnePoint.map_smul (Rat.castHom ℝ) g y⟩

theorem rationalCuspTranslate_val (g : Gq) (x : ManinCusps) :
    (rationalCuspTranslate g x).val = (g.map (Rat.castHom ℝ)) • x.val := by
  unfold rationalCuspTranslate realOfRat
  rfl

theorem rationalCuspTranslate_mul (g h : Gq) (x : ManinCusps) :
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
  change (cuspDegree.comp (Finsupp.lmapDomain ℤ ℤ (rationalCuspTranslate g))) x = cuspDegree x
  rw [cuspDegree_lmapDomain]

@[no_expose] def rationalDegreeZeroRep : Representation ℤ Gq CuspDegreeZero where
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

@[no_expose] def ratGL (A : Mat2) (hA : A.det ≠ 0) : Gq :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (ratMat A) (by
    rw [← RingHom.map_det]
    change ((A.det : ℤ) : ℚ) ≠ 0
    exact_mod_cast hA)

theorem ratGL_entry (A : Mat2) (hA : A.det ≠ 0) (i j : Fin 2) :
    ratGL A hA i j = (A i j : ℚ) := by
  unfold ratGL ratMat
  rfl

private theorem ratGL_mul (A B : Mat2) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    ratGL (A*B) (by rw [det_mul]; exact mul_ne_zero ha hb) = ratGL A ha * ratGL B hb := by
  apply Units.ext
  change ratMat (A*B) = ratMat A * ratMat B
  exact map_mul _ _ _

private theorem ratGL_integral (g : SL(2, ℤ)) :
    ratGL (g : Mat2) (by rw [det_coe]; norm_num) = mapGL ℚ g := by
  apply Units.ext
  rfl


/-- The rational matrix underlying an integral nonsingular representative. -/
theorem ratGL_val (A : Mat2) (hA : A.det ≠ 0) :
    (ratGL A hA).val = (Int.castRingHom ℚ).mapMatrix A := by
  unfold ratGL ratMat
  rfl

/-- An integral refactorization gives the same equality in rational GL₂. -/
theorem ratGL_mul_refactor (A B : Mat2) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (g z : SL(2, ℤ)) (h : A * (g : Mat2) = (z : Mat2) * B) :
    ratGL A ha * mapGL ℚ g = mapGL ℚ z * ratGL B hb := by
  apply Units.ext
  change ratMat A * ratMat (g : Mat2) = ratMat (z : Mat2) * ratMat B
  rw [← map_mul, ← map_mul, h]

/-- An integral refactorization transports the same actual cusp point. -/
theorem rationalCuspTranslate_refactor (A B : Mat2) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (g z : SL(2, ℤ)) (h : A * (g : Mat2) = (z : Mat2) * B) (x : ManinCusps) :
    rationalCuspTranslate (ratGL A ha) (maninCuspTranslate (projectiveModularQuotient g) x) =
      maninCuspTranslate (projectiveModularQuotient z) (rationalCuspTranslate (ratGL B hb) x) := by
  rw [← rationalCuspTranslate_integral g, ← rationalCuspTranslate_integral z,
    ← rationalCuspTranslate_mul, ← rationalCuspTranslate_mul, ratGL_mul_refactor A B ha hb g z h]

def translationMatrix (b : ℤ) : Mat2 := !![1, b; 0, 1]


def matrixAct (A : Mat2) (hA : A.det ≠ 0) : Module.End ℤ CuspDegreeZero :=
  rationalDegreeZeroRep (ratGL A hA)

theorem matrixAct_mul (A B : Mat2) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    matrixAct (A*B) (by rw [det_mul]; exact mul_ne_zero ha hb) =
      matrixAct A ha * matrixAct B hb := by
  simp only [matrixAct, ratGL_mul A B ha hb, map_mul]

theorem matrixAct_eq {A B : Mat2} (ha : A.det ≠ 0) (hb : B.det ≠ 0) (h : A = B) :
    matrixAct A ha = matrixAct B hb := by
  subst B
  rfl

theorem matrixAct_integral (Γ : Subgroup P) (a : Γ)
    (z : SL(2, ℤ)) (hz : projectiveModularQuotient z = a.val) :
    matrixAct (z : Mat2) (by rw [det_coe]; norm_num) = cuspDegreeZeroRep Γ a := by
  rw [matrixAct, ratGL_integral]
  exact rationalDegreeZeroRep_integral Γ a z hz

abbrev cuspQ (N : ℕ) : CuspDegreeZero →ₗ[ℤ] WeightTwoSymbols (Gamma0Projective N) :=
  Representation.Coinvariants.mk (cuspDegreeZeroRep (Gamma0Projective N))


theorem det_smul_nonzero (a : ℤ) (A : Mat2) (ha : a ≠ 0) (hA : A.det ≠ 0) :
    (a • A).det ≠ 0 := by
  rw [det_smul]
  exact mul_ne_zero (pow_ne_zero _ ha) hA

private theorem scalar_real_entry (b : ℤ) (h : (b • (1 : Mat2)).det ≠ 0) (i j : Fin 2) :
    (realOfRat (ratGL (b • (1 : Mat2)) h)) i j = (b : ℝ) * (if i = j then 1 else 0) := by
  change ((((b • (1 : Mat2)) i j : ℤ) : ℚ) : ℝ) = _
  by_cases hij : i = j <;> simp [Matrix.smul_apply, hij]

theorem matrixAct_scalar (b : ℤ) (hb : b ≠ 0) :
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

theorem matrixAct_scale (b : ℤ) (A : Mat2) (hb : b ≠ 0) (hA : A.det ≠ 0) :
    matrixAct (b • A) (det_smul_nonzero b A hb hA) = matrixAct A hA := by
  calc
    _ = matrixAct ((b • (1 : Mat2))*A)
      (by rw [det_mul]; exact mul_ne_zero (det_smul_nonzero b 1 hb (by simp)) hA) :=
        matrixAct_eq _ _ (by rw [Matrix.smul_mul, one_mul])
    _ = _ := by
      rw [matrixAct_mul _ A (det_smul_nonzero b 1 hb (by simp)) hA, matrixAct_scalar b hb, one_mul]

/-- An integral translation as a determinant-one matrix. -/
def translSL (b : ℤ) : SL(2, ℤ) := ⟨translationMatrix b, by simp [translationMatrix, det_fin_two]⟩

/-- An integral translation belongs to every level subgroup. -/
theorem translSL_mem (N : ℕ) (b : ℤ) : translSL b ∈ Gamma0 N := by
  apply Gamma0_mem.mpr
  change ((translationMatrix b) 1 0 : ZMod N) = 0
  simp [translationMatrix]

def translAct (b : ℤ) : Module.End ℤ CuspDegreeZero :=
  matrixAct (translationMatrix b) (by simp [translationMatrix, det_fin_two])

theorem cuspQ_translAct (N : ℕ) (b : ℤ) (x : CuspDegreeZero) :
    cuspQ N (translAct b x) = cuspQ N x := by
  let a : Gamma0Projective N :=
    ⟨projectiveModularQuotient (translSL b), ⟨translSL b, translSL_mem N b, rfl⟩⟩
  have he : translAct b = cuspDegreeZeroRep (Gamma0Projective N) a :=
    matrixAct_integral _ a (translSL b) rfl
  rw [he]
  exact Representation.Coinvariants.mk_self_apply _ _ _


theorem rationalDegreeZeroRep_edge (g : Gq) (x y : ManinCusps) :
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


private theorem realOfRat_ratGL_entry (A : Mat2) (hA : A.det ≠ 0) (i j : Fin 2) :
    realOfRat (ratGL A hA) i j = (A i j : ℝ) := by
  change (((A i j : ℤ) : ℚ) : ℝ) = (A i j : ℝ)
  norm_cast

theorem ratGL_real_entry (A : Mat2) (hA : A.det ≠ 0) (i j : Fin 2) :
    ((ratGL A hA).map (Rat.castHom ℝ)) i j = (A i j : ℝ) :=
  realOfRat_ratGL_entry A hA i j

theorem upperCusp_val (a b d : ℤ) (hd : d ≠ 0)
    (hA : (!![a, b; 0, d] : Mat2).det ≠ 0) (x : ManinCusps) :
    (rationalCuspTranslate (ratGL !![a, b; 0, d] hA) x).val =
      OnePoint.map (fun z : ℝ => ((a : ℝ) * z + b) / d) x.val := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  change realOfRat (ratGL _ hA) • x.val = _
  cases x.val with
  | infty => simp [OnePoint.smul_infty_eq_self_iff, realOfRat_ratGL_entry]
  | coe z => simp [OnePoint.smul_some_eq_ite, realOfRat_ratGL_entry, hdR]

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.HeckeMatrix
