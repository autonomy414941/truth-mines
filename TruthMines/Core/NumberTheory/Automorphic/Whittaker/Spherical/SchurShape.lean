module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Theorem
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.Support
public import Mathlib.Algebra.MvPolynomial.Funext
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.Factorization

/-! Minuscule Pieri identities and the Schur shape characterization. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open Arith Intertwining Whittaker.Exhaustion
open scoped BigOperators

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
variable (α : Fin n → ℂˣ)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Nv" => inversionUnipotent Fv (Fin.revPerm (n := n))

section MinusculePart

open Matrix Set Topology Filter Representation RankinSelberg
open LinearAlgebra.GeneralLinear Minuscule Whittaker.Genericity

section

local notation "π" => (v.uniformizer : Fv)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "O" => Place.subring (Place.fin v)
local notation "Nint" => inversionUnipotentIntegers v (Fin.revPerm (n := n))

def stepTuple (I : Finset (Fin n)) (i : Fin n) : ℤ := if i ∈ I then 1 else 0

def torusUnits (m : Fin n → ℤ) (i : Fin n) : Fvˣ := v.uniformizer ^ m i

private theorem torusUnits_add (m l : Fin n → ℤ) :
    torusUnits v (m+l) = torusUnits v m * torusUnits v l :=
  funext fun _ => zpow_add _ _ _

theorem borel_diag_orders (m : Fin n → ℤ) :
    (fun i => v.ord (upperBorelDiagonal n (diagonalInBorel (torusUnits v m)) i)) = m := by
  funext i
  simp [torusUnits,v.ord_zpow,v.ord_uniformizer]

private theorem minusculeDiagonal_eq_torus (I : Finset (Fin n)) :
    minusculeDiagonal v I = iwasawaDiagonal v (stepTuple I) := by
  apply congrArg (Gn.diag : (Fin n → Fvˣ) → Gv)
  funext i
  by_cases hi : i ∈ I <;> simp [stepTuple,hi]

theorem torusDiagonal_mul (m l : Fin n → ℤ) :
    iwasawaDiagonal v (m + l) = iwasawaDiagonal v m * iwasawaDiagonal v l := by
  change Gn.diag (torusUnits v (m+l)) = Gn.diag (torusUnits v m) * Gn.diag (torusUnits v l)
  rw [torusUnits_add,map_mul]

theorem conj_dominant_integral (m : Fin n → ℤ) (hm : Antitone m)
    (u : Nv) (hu : u ∈ Nint) : diagConjUpper v (torusUnits v m) u ∈ Nint := by
  apply diagConjUpper_preserves_integral v _ _ u hu
  intro i j hij
  have he : ((torusUnits v m i / torusUnits v m j : Fvˣ) : Fv) = π^(m i-m j) := by
    simp [torusUnits, div_eq_mul_inv, ← _root_.zpow_sub, Units.val_zpow_eq_zpow_val]
  rw [he]
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (hm hij.le))
  rw [hk, zpow_natCast]
  exact uniformizer_natPow_integral v k

private def liftedUnipotentLongest (I : Finset (Fin n))
    (c : minusculeFreePositions I → Local.res Fv) : Nv :=
  ⟨(liftedUnipotent v I c).val, by
    rw [longestInversion_eq_upperUnipotent]
    exact mem_upperUnipotent_of_diagonal_one v (liftedUnipotentBorel v I c)
      (liftedUnipotentBorel_diagonal v I c)⟩

theorem IsSphericalWhittaker.schubert_cell {ψ : Nv→*ℂˣ}
    {W : Gv→ℂ} (hW : IsSphericalWhittaker v ψ W) (hψ : IsConductorZero v ψ)
    (m : Fin n → ℤ) (hm : Antitone m) (I : Finset (Fin n))
    (c : minusculeFreePositions I → Local.res Fv) :
    W (iwasawaDiagonal v m * (schubertRepresentative v I c).val) =
      W (iwasawaDiagonal v (m+stepTuple I)) := by
  let u := liftedUnipotentLongest v I c
  let u' := diagConjUpper v (torusUnits v m) u
  let d := iwasawaDiagonal v m
  have hu : u ∈ Nint := (liftedUnipotent v I c).property
  have hu' := hψ.trivial_integral u' (conj_dominant_integral v m hm u hu)
  have he : d * (schubertRepresentative v I c).val =
      u'.val * iwasawaDiagonal v (m+stepTuple I) := by
    rw [schubertRepresentative_val, torusDiagonal_mul, ← minusculeDiagonal_eq_torus]
    change d * (u.val * minusculeDiagonal v I) =
      (d*u.val*d⁻¹)*(d*minusculeDiagonal v I)
    group
  change W (d * (schubertRepresentative v I c).val) = _
  rw [he,hW.left,hu',Units.val_one,one_mul]

theorem whittaker_schubert_cell (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (m : Fin n → ℤ) (hm : Antitone m) (I : Finset (Fin n))
    (c : minusculeFreePositions I → Local.res Fv) :
    sphericalWhittaker v α ψ hψ.smoothGeneric
      (iwasawaDiagonal v m * (schubertRepresentative v I c).val) =
    sphericalWhittaker v α ψ hψ.smoothGeneric (iwasawaDiagonal v (m+stepTuple I)) :=
  (sphericalWhittaker_isSpherical v α ψ hψ.smoothGeneric).schubert_cell v hψ m hm I c

/-- The minuscule double-coset eigen-equations on an actual right
hyperspecial-invariant function. They are the standard spherical Hecke
operators, not the Schur formula to be proved. -/
def HasMinusculeEigenvalues (W : Gv→ℂ) : Prop :=
  ∀ (I : Finset (Fin n)) (g : Gv),
    (∑ c ∈ (sphericalCosetSupport_finite v (minusculeDiagonal v I)).toFinset,
      W (g*Quotient.out c)) =
      ((residueCardSqrt v : ℂ)^(I.card*(n-I.card))*minusculeEulerCoefficient α I.card)*W g

set_option maxHeartbeats 800000 in
theorem sphericalWhittaker_hasMinusculeEigenvalues (ψ : Nv→*ℂˣ) (hψ : SmoothGeneric ψ) :
    HasMinusculeEigenvalues v α (sphericalWhittaker v α ψ hψ) := by
  intro I d
  classical
  let a := minusculeDiagonal v I
  let πG := unramifiedPrincipalSeries v α
  let w := normalizedSphericalVector v α
  let W := sphericalWhittaker v α ψ hψ
  let hS := sphericalCosetSupport_finite v a
  let l : UnramifiedPrincipalSeriesSpace v α →ₗ[ℂ] ℂ :=
    (whittakerFunctional v α ψ hψ).comp (πG d)
  let t : ℂ := (residueCardSqrt v : ℂ)^(I.card*(n-I.card))*minusculeEulerCoefficient α I.card
  have hHecke := congrArg (fun w : UnramifiedSphericalSpace v α => l w.val)
    (sphericalHeckeOperator_minuscule_apply v α I w)
  change l (∑ c ∈ hS.toFinset, πG (Quotient.out c) w.val) = l (t • w.val) at hHecke
  rw [map_sum,map_smul] at hHecke
  have hL (x : Gv) : l (πG x w.val) = W (d*x) := by
    change _ = whittakerFunctional v α ψ hψ (πG (d*x) w.val)
    rw [map_mul]
    rfl
  simp only [hL,smul_eq_mul] at hHecke
  exact hHecke

set_option maxHeartbeats 800000 in
theorem IsSphericalWhittaker.minuscule_raw {ψ : Nv→*ℂˣ} {W : Gv→ℂ}
    (hW : IsSphericalWhittaker v ψ W) (hψ : IsConductorZero v ψ)
    (hEigen : HasMinusculeEigenvalues v α W)
    (m : Fin n→ℤ) (hm : Antitone m) (I : Finset (Fin n)) :
    ((residueCardSqrt v : ℂ)^(I.card*(n-I.card)) * minusculeEulerCoefficient α I.card) *
      W (iwasawaDiagonal v m) =
    ∑ J : {J : Finset (Fin n) // J.card=I.card},
      (v.asIdeal.absNorm : ℂ)^(minusculeFreePositions J.val).card *
        W (iwasawaDiagonal v (m+stepTuple J.val)) := by
  classical
  let d := iwasawaDiagonal v m
  let : Fintype (Local.res Fv) := Fintype.ofFinite _
  let JType := {J : Finset (Fin n) // J.card=I.card}
  have hc (x y : Gv) (eq : QuotientGroup.mk (s:=Kv) x=QuotientGroup.mk y) :
      W (d*x)=W (d*y) := hW.right_coset_eq v d x y eq
  have hq : Fintype.card (Local.res Fv)=v.asIdeal.absNorm :=
    Nat.card_eq_fintype_card.symm.trans v.card_res
  calc
    _ = ∑ c ∈ (sphericalCosetSupport_finite v (minusculeDiagonal v I)).toFinset,
        W (d*Quotient.out c) := (hEigen I d).symm
    _ = ∑ J : JType, ∑ c : minusculeFreePositions J.val→Local.res Fv,
        W (d*(schubertRepresentative v J.val c).val) :=
      minusculeCosetSum_eq_schubert (M:=ℂ) v I (fun x=>W (d*x)) hc
    _ = _ := by
      simp only [d,hW.schubert_cell v hψ m hm,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,Fintype.card_fun,Fintype.card_coe,hq,Nat.cast_pow]
      rfl

theorem minusculeWhittaker_raw (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (m : Fin n → ℤ) (hm : Antitone m) (I : Finset (Fin n)) :
    ((residueCardSqrt v : ℂ)^(I.card*(n-I.card)) * minusculeEulerCoefficient α I.card) *
       sphericalWhittaker v α ψ hψ.smoothGeneric (iwasawaDiagonal v m) =
    ∑ J : {J : Finset (Fin n) // J.card = I.card},
      (v.asIdeal.absNorm : ℂ)^(minusculeFreePositions J.val).card *
        sphericalWhittaker v α ψ hψ.smoothGeneric (iwasawaDiagonal v (m+stepTuple J.val)) :=
  (sphericalWhittaker_isSpherical v α ψ hψ.smoothGeneric).minuscule_raw v α hψ
    (sphericalWhittaker_hasMinusculeEigenvalues v α ψ hψ.smoothGeneric) m hm I

end

section

def torusHalf (m : Fin n → ℤ) : ℂ :=
  (borelHalfModulus v n (diagonalInBorel (torusUnits v m)) : ℂ)

private theorem torusHalf_ne_zero (m : Fin n → ℤ) : torusHalf v m ≠ 0 :=
  (borelHalfModulus v n (diagonalInBorel (torusUnits v m))).ne_zero

/-- The spherical half modulus is multiplicative on the torus exponents. -/
theorem torusHalf_add (m k : Fin n → ℤ) :
    torusHalf v (m+k) = torusHalf v m * torusHalf v k := by
  simp only [torusHalf,torusUnits_add,diagonalInBorel_mul,map_mul,Units.val_mul]

private theorem torusHalf_step (I : Finset (Fin n)) :
    (v.asIdeal.absNorm : ℂ)^(minusculeFreePositions I).card * torusHalf v (stepTuple I) =
      (residueCardSqrt v : ℂ)^(I.card*(n-I.card)) := by
  let b := diagonalInBorel (torusUnits v (stepTuple I))
  have hb (i : Fin n) : v.ord (upperBorelDiagonal n b i) = if i ∈ I then 1 else 0 := by
    simp only [b,upperBorelDiagonal_diagonalInBorel,torusUnits,stepTuple]
    split <;> simp [v.ord_uniformizer]
  have hc : normalizedUnramifiedCharacter v (fun _ : Fin n => 1) b = borelHalfModulus v n b := by
    unfold normalizedUnramifiedCharacter
    change unramifiedBorelCharacter v (fun _ : Fin n => 1) b * borelHalfModulus v n b = _
    change (∏ i : Fin n, (1 : ℂˣ)^v.ord (upperBorelDiagonal n b i)) * borelHalfModulus v n b = _
    simp
  have h := minuscule_normalizedCharacter_compensation v (fun _ : Fin n => 1) I b hb
  rw [hc] at h
  simp only [Finset.prod_const_one,mul_one] at h
  change _ * (borelHalfModulus v n b : ℂ) = _
  rw [← residueCardSqrt_sq v,← pow_mul]
  exact congrArg (Units.coeHom ℂ) h

/-- Divide an actual spherical eigenfunction on the torus by the
existing modulus half-character. -/
def normalizedEigenTorusValue (W : FinitePlaceGL n v→ℂ) (m : Fin n→ℤ) : ℂ :=
  W (iwasawaDiagonal v m) / torusHalf v m

theorem eigenTorus_value_eq (W : FinitePlaceGL n v→ℂ) (m : Fin n→ℤ) :
    W (iwasawaDiagonal v m)=torusHalf v m * normalizedEigenTorusValue v W m := by
  unfold normalizedEigenTorusValue
  rw [mul_comm,div_mul_cancel₀ _ (torusHalf_ne_zero v m)]

def normalizedTorusValue (ψ : Nv →* ℂˣ) (hψ : SmoothGeneric ψ) (m : Fin n → ℤ) : ℂ :=
  sphericalWhittaker v α ψ hψ (iwasawaDiagonal v m) / torusHalf v m

/-- Recover the ordinary value from the modulus-normalized value. -/
theorem torus_value_eq (ψ : Nv →* ℂˣ) (hψ : SmoothGeneric ψ) (m : Fin n → ℤ) :
    sphericalWhittaker v α ψ hψ (iwasawaDiagonal v m) =
      torusHalf v m * normalizedTorusValue v α ψ hψ m :=
  eigenTorus_value_eq v (sphericalWhittaker v α ψ hψ) m

theorem IsSphericalWhittaker.normalized_non_dominant {ψ : Nv→*ℂˣ}
    {W : FinitePlaceGL n v→ℂ} (hW : IsSphericalWhittaker v ψ W)
    (hψ : IsConductorZero v ψ) (m : Fin n→ℤ) (hm : ¬ Antitone m) :
    normalizedEigenTorusValue v W m=0 := by
  by_contra h
  have hstep (i j : Fin n) (hij : IsSimpleRoot i j) : m j ≤ m i := by
    by_contra hle
    have hzero := hW.torus_eq_zero_of_adjacent_ascent v hψ m hij (lt_of_not_ge hle)
    exact h (by unfold normalizedEigenTorusValue; rw [hzero,zero_div])
  apply hm
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    exact Fin.antitone_iff_succ_le.mpr (fun i => hstep i.castSucc i.succ rfl)

theorem normalizedTorusValue_non_dominant (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (m : Fin n → ℤ) (hm : ¬ Antitone m) : normalizedTorusValue v α ψ hψ.smoothGeneric m = 0 :=
  (sphericalWhittaker_isSpherical v α ψ hψ.smoothGeneric).normalized_non_dominant v hψ m hm

theorem IsSphericalWhittaker.pieri {ψ : Nv→*ℂˣ} {W : FinitePlaceGL n v→ℂ}
    (hWh : IsSphericalWhittaker v ψ W) (hψ : IsConductorZero v ψ)
    (hEigen : HasMinusculeEigenvalues v α W)
    (m : Fin n→ℤ) (hm : Antitone m) (I : Finset (Fin n)) :
    minusculeEulerCoefficient α I.card*normalizedEigenTorusValue v W m =
      ∑ J : {J : Finset (Fin n) // J.card=I.card},
        normalizedEigenTorusValue v W (m+stepTuple J.val) := by
  classical
  let C : ℂ := (residueCardSqrt v : ℂ)^(I.card*(n-I.card))
  let D := torusHalf v m
  let e := minusculeEulerCoefficient α I.card
  let F := normalizedEigenTorusValue v W
  let JT := {J : Finset (Fin n) // J.card = I.card}
  have hW (x : Fin n → ℤ) : W (iwasawaDiagonal v x) = torusHalf v x * F x :=
    eigenTorus_value_eq v W x
  have hC : C ≠ 0 := pow_ne_zero _ (residueCardSqrt v).ne_zero
  have hD : D ≠ 0 := torusHalf_ne_zero v m
  change e*F m = ∑ J : JT, F (m+stepTuple J.val)
  apply mul_left_cancel₀ (a := C*D) (mul_ne_zero hC hD)
  calc
    _ = (C*e) * W (iwasawaDiagonal v m) := by
      rw [hW]
      change (C*D)*(e*F m) = (C*e)*(D*F m)
      ring
    _ = ∑ J : JT, (v.asIdeal.absNorm : ℂ)^(minusculeFreePositions J.val).card *
      W (iwasawaDiagonal v (m+stepTuple J.val)) := hWh.minuscule_raw v α hψ hEigen m hm I
    _ = ∑ J : JT, (C*D) * F (m+stepTuple J.val) := by
      apply Finset.sum_congr rfl
      intro J _
      let q : ℂ := (v.asIdeal.absNorm : ℂ)^(minusculeFreePositions J.val).card
      let M := torusHalf v (stepTuple J.val)
      let z := F (m+stepTuple J.val)
      have hq : q*M = C := by simpa only [C,J.property] using torusHalf_step v J.val
      rw [hW,torusHalf_add]
      change q*((D*M)*z) = (C*D)*z
      rw [← hq]
      ring
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem minusculeWhittaker_pieri (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (m : Fin n → ℤ) (hm : Antitone m) (I : Finset (Fin n)) :
    minusculeEulerCoefficient α I.card * normalizedTorusValue v α ψ hψ.smoothGeneric m =
    ∑ J : {J : Finset (Fin n) // J.card = I.card},
      normalizedTorusValue v α ψ hψ.smoothGeneric (m + stepTuple J.val) :=
  (sphericalWhittaker_isSpherical v α ψ hψ.smoothGeneric).pieri v α hψ
    (sphericalWhittaker_hasMinusculeEigenvalues v α ψ hψ.smoothGeneric) m hm I

end

end MinusculePart

section

open Intertwining.Smooth (descentExponents)

section SchurTriangularPart

def schurRows (shape : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < shape i

def peelShape (shape : Fin n → ℕ) (i : Fin n) : ℕ := shape i - 1

def addStrip (shape : Fin n → ℕ) (J : Finset (Fin n)) (i : Fin n) : ℕ :=
  shape i + if i ∈ J then 1 else 0

def cellRank (i : Fin n) : ℕ := n - i.val

def shapeRank (shape : Fin n → ℕ) : ℕ := ∑ i, cellRank i * shape i

theorem addStrip_peel_self (shape : Fin n → ℕ) : addStrip (peelShape shape) (schurRows shape) = shape := by
  funext i
  by_cases h : 0 < shape i
  · simp [addStrip,peelShape,schurRows,h,Nat.sub_add_cancel (show 1 ≤ shape i from h)]
  · have h0 : shape i = 0 := by omega
    simp [addStrip,peelShape,schurRows,h0]

private theorem cellRank_lt_of_lt {i j : Fin n} (h : i < j) : cellRank j < cellRank i := by
  change i.val < j.val at h
  have hj := j.isLt
  simp only [cellRank]
  omega

private theorem rows_prefix (shape : Fin n → ℕ) (hshape : Antitone shape) {i j : Fin n}
    (hi : i ∈ schurRows shape) (hj : j ∉ schurRows shape) : i < j := by
  by_contra h
  have hi0 : 0 < shape i := (Finset.mem_filter.mp hi).2
  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi0.trans_le (hshape (le_of_not_gt h))⟩)

private theorem rank_addStrip (shape : Fin n → ℕ) (I : Finset (Fin n)) :
    shapeRank (addStrip shape I) = shapeRank shape + ∑ i ∈ I, cellRank i := by
  simp only [shapeRank,addStrip,Nat.mul_add,Finset.sum_add_distrib]
  congr 1
  have he (i : Fin n) : cellRank i * (if i∈I then 1 else 0) =
      if i∈I then cellRank i else 0 := by by_cases hi : i∈I <;> simp [hi]
  simp only [he,← Finset.sum_filter]
  simp

private theorem prefix_rank_max (shape : Fin n → ℕ) (hshape : Antitone shape)
    (I : Finset (Fin n)) (hI : I.card = (schurRows shape).card) (hne : I ≠ schurRows shape) :
    (∑ i ∈ I, cellRank i) < ∑ i ∈ schurRows shape, cellRank i := by
  let J := schurRows shape
  change I.card = J.card at hI
  change I ≠ J at hne
  have hN : (I\J).Nonempty := by
    by_contra h
    apply hne
    apply Finset.eq_of_subset_of_card_le _ hI.ge
    intro i hi
    by_contra hj
    exact h ⟨i,Finset.mem_sdiff.mpr ⟨hi,hj⟩⟩
  have hJ : J.Nonempty := by
    have hi : 0 < I.card := Finset.card_pos.mpr (hN.mono Finset.sdiff_subset)
    exact Finset.card_pos.mp (hI ▸ hi)
  let a := J.max' hJ
  have ha : a ∈ J := Finset.max'_mem J hJ
  have hcard : (I\J).card = (J\I).card := by
    have h₁ := Finset.card_sdiff_add_card_inter I J
    have h₂ := Finset.card_sdiff_add_card_inter J I
    rw [Finset.inter_comm J I] at h₂
    omega
  have hs₁ : (∑ i ∈ I\J, cellRank i) < ∑ i ∈ I\J, cellRank a := by
    have hlt (i : Fin n) (hi : i∈I\J) : cellRank i < cellRank a :=
      cellRank_lt_of_lt (rows_prefix shape hshape ha (Finset.mem_sdiff.mp hi).2)
    obtain ⟨i,hi⟩ := hN
    exact Finset.sum_lt_sum (fun j hj => (hlt j hj).le) ⟨i,hi,hlt i hi⟩
  have hs₂ : (∑ i ∈ J\I, cellRank a) ≤ ∑ i ∈ J\I, cellRank i := by
    apply Finset.sum_le_sum
    intro i hi
    have hh := Finset.le_max' J i (Finset.mem_sdiff.mp hi).1
    change i.val ≤ a.val at hh
    unfold cellRank
    omega
  have hs : (∑ i ∈ I\J, cellRank i) < ∑ i ∈ J\I, cellRank i := by
    have he : (∑ i ∈ I\J, cellRank a) = ∑ i ∈ J\I, cellRank a := by simp [hcard]
    exact (hs₁.trans_eq he).trans_le hs₂
  have h₁ := Finset.sum_inter_add_sum_sdiff I J cellRank
  have h₂ := Finset.sum_inter_add_sum_sdiff J I cellRank
  rw [Finset.inter_comm J I] at h₂
  change (∑ i ∈ I, cellRank i) < ∑ i ∈ J, cellRank i
  omega

theorem rank_addStrip_peel_lt (shape : Fin n → ℕ) (hshape : Antitone shape)
    (I : Finset (Fin n)) (hI : I.card = (schurRows shape).card) (hne : I ≠ schurRows shape) :
    shapeRank (addStrip (peelShape shape) I) < shapeRank shape := by
  rw [← addStrip_peel_self shape,rank_addStrip,rank_addStrip,addStrip_peel_self shape]
  exact Nat.add_lt_add_left (prefix_rank_max shape hshape I hI hne) _

theorem rank_peel_lt (shape : Fin n → ℕ) (hshape : shape ≠ 0) : shapeRank (peelShape shape) < shapeRank shape := by
  classical
  have hx : ∃ i, shape i ≠ 0 := by
    by_contra h
    apply hshape
    funext i
    by_contra hi
    exact h ⟨i,hi⟩
  obtain ⟨i,hi⟩ := hx
  unfold shapeRank
  apply Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_left _ (Nat.sub_le (shape j) 1))
  refine ⟨i,Finset.mem_univ i,?_⟩
  have hw : 0 < cellRank i := Nat.sub_pos_of_lt i.isLt
  exact Nat.mul_lt_mul_of_pos_left (show shape i - 1 < shape i by omega) hw

theorem antitone_peel {shape : Fin n → ℕ} (hshape : Antitone shape) : Antitone (peelShape shape) :=
  fun _ _ h => Nat.sub_le_sub_right (hshape h) _

abbrev SchurPartition (n : ℕ) := {shape : Fin n → ℕ // Antitone shape}

abbrev StripSet (r : ℕ) := {I : Finset (Fin n) // I.card = r}

/-- The triangular Pieri recurrence decreases weighted shape rank. -/
noncomputable def schurTriangular (shape : SchurPartition n) : MvPolynomial (Fin n) ℂ :=
  if _h0 : shape.val = 0 then 1 else
  let p : SchurPartition n := ⟨peelShape shape.val,antitone_peel shape.property⟩
  let J := schurRows shape.val
  MvPolynomial.esymm (Fin n) ℂ J.card * schurTriangular p -
    ∑ I : StripSet (n := n) J.card,
      if hI : I.val ≠ J ∧ Antitone (addStrip p.val I.val)
      then schurTriangular ⟨addStrip p.val I.val,hI.2⟩ else 0
termination_by shapeRank shape.val
decreasing_by
  · exact rank_peel_lt shape.val _h0
  · exact rank_addStrip_peel_lt shape.val shape.property I.val I.property hI.1

end SchurTriangularPart

section SchurCharacterPart

variable (x : Fin n → ℂ)

/-- Uniqueness of the vertical-strip recurrence. -/
theorem eq_eval_schurTriangular_of_pieri (F : (Fin n → ℕ) → ℂ)
    (hzero : ∀ s, ¬ Antitone s → F s = 0)
    (hP : ∀ s, Antitone s → ∀ J : Finset (Fin n),
      MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℂ J.card) * F s =
        ∑ I : StripSet (n := n) J.card, F (addStrip s I.val))
    (s : SchurPartition n) :
    F s.val = F 0 * MvPolynomial.eval x (schurTriangular s) := by
  classical
  refine (measure (fun p : SchurPartition n => shapeRank p.val)).wf.induction
    (C := fun t => F t.val = F 0 * MvPolynomial.eval x (schurTriangular t)) s ?_
  intro s ih
  by_cases h0 : s.val = 0
  · rw [schurTriangular,dite_eq_left h0,h0,map_one,mul_one]
  let p : SchurPartition n := ⟨peelShape s.val,antitone_peel s.property⟩
  let J := schurRows s.val
  let T := StripSet (n := n) J.card
  let I₀ : T := ⟨J,rfl⟩
  let altTerm (I : T) : ℂ :=
    if I.val ≠ J ∧ Antitone (addStrip p.val I.val) then F (addStrip p.val I.val) else 0
  let altP (I : T) : MvPolynomial (Fin n) ℂ :=
    if hI : I.val ≠ J ∧ Antitone (addStrip p.val I.val)
    then schurTriangular ⟨addStrip p.val I.val,hI.2⟩ else 0
  have hp : F p.val = F 0 * MvPolynomial.eval x (schurTriangular p) :=
    ih p (rank_peel_lt s.val h0)
  have hsum : (∑ I : T, F (addStrip p.val I.val)) = F s.val + ∑ I : T, altTerm I := by
    have hsplit (I : T) : F (addStrip p.val I.val) =
        (if I = I₀ then F s.val else 0) + altTerm I := by
      by_cases hI : I = I₀
      · subst I
        have hs : addStrip p.val I₀.val = s.val := addStrip_peel_self s.val
        simp [altTerm,hs,I₀]
      · have hIne : I.val ≠ J := fun h => hI (Subtype.ext h)
        by_cases hk : Antitone (addStrip p.val I.val)
        · simp [hI,altTerm,hIne,hk]
        · simp [hI,altTerm,hIne,hk,hzero _ hk]
    simp only [hsplit,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single I₀]
    · simp
    · intro I _ hI
      simp [hI]
    · simp
  have hAE : (∑ I : T, altTerm I) = F 0 * MvPolynomial.eval x (∑ I : T, altP I) := by
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I _
    by_cases hI : I.val ≠ J ∧ Antitone (addStrip p.val I.val)
    · let s' : SchurPartition n := ⟨addStrip p.val I.val,hI.2⟩
      have hrank : shapeRank s'.val < shapeRank s.val :=
        rank_addStrip_peel_lt s.val s.property I.val I.property hI.1
      simpa only [altP,altTerm,dite_eq_left hI,ite_eq_left hI] using (ih s' hrank)
    · simp only [altP,altTerm,dite_eq_right hI,ite_eq_right hI,map_zero,mul_zero]
  have hPp := hP p.val p.property J
  rw [hsum] at hPp
  calc
    F s.val = MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℂ J.card) * F p.val - ∑ I : T, altTerm I := by
      linear_combination -hPp
    _ = _ := by
      have hdef : schurTriangular s = MvPolynomial.esymm (Fin n) ℂ J.card*schurTriangular p - ∑ I : T, altP I := by
        rw [schurTriangular,dite_eq_right h0]
      rw [hp,hAE,hdef]
      rw [map_sub,map_mul]
      ring

end SchurCharacterPart

section AlternantPart

open Matrix

def alternantMatrix (m : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (α i : ℂ) ^ m j

def alternant (m : Fin n → ℤ) : ℂ := (alternantMatrix α m).det

def staircase (i : Fin n) : ℤ := (descentExponents i : ℤ)

private theorem staircase_eq (i : Fin n) : staircase i = (n : ℤ) - 1 - i.val := by
  have hi := i.isLt
  simp only [staircase,descentExponents]
  omega

def centeredAlternant (m : Fin n → ℤ) : ℂ := alternant α (m+staircase)

private theorem coeff_invariant (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    minusculeEulerCoefficient (α ∘ σ) r = minusculeEulerCoefficient α r := by
  unfold minusculeEulerCoefficient
  rw [eulerPolynomial_ofInducingValues,eulerPolynomial_ofInducingValues]
  have hp : (∏ i, (1-Polynomial.C (α (σ i) : ℂ)*Polynomial.X)) =
      ∏ i, (1-Polynomial.C (α i : ℂ)*Polynomial.X) :=
    σ.prod_comp Finset.univ (fun i => 1 - Polynomial.C (α i : ℂ)*Polynomial.X)
      (by intro i _; exact Finset.mem_univ i)
  change (-1 : ℂ)^r * (∏ i, (1-Polynomial.C (α (σ i) : ℂ)*Polynomial.X)).coeff r =
    (-1 : ℂ)^r * (∏ i, (1-Polynomial.C (α i : ℂ)*Polynomial.X)).coeff r
  rw [hp]

private theorem coeff_subset_after_perm (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    (∑ J : StripSet (n := n) r, ∏ i ∈ J.val, (α (σ i) : ℂ)) = minusculeEulerCoefficient α r := by
  rw [← coeff_invariant α σ, minusculeEulerCoefficient_eq_sum]
  exact (Finset.sum_subtype _ (by intro J; simp [Finset.mem_powersetCard])
    (fun J => ∏ i ∈ J, (α (σ i) : ℂ))).symm

private theorem product_add_step (σ : Equiv.Perm (Fin n)) (m : Fin n → ℤ)
    (I : Finset (Fin n)) :
    (∏ i, (α (σ i) : ℂ)^(m i + stepTuple I i)) =
      (∏ i, (α (σ i) : ℂ)^m i) * ∏ i ∈ I, (α (σ i) : ℂ) := by
  simp only [zpow_add₀ (α (σ _)).ne_zero,Finset.prod_mul_distrib]
  congr 1
  have h (i : Fin n) : (α (σ i) : ℂ)^stepTuple I i = if i∈I then (α (σ i) : ℂ) else 1 := by
    by_cases hi : i ∈ I <;> simp [stepTuple,hi]
  simp only [h,← Finset.prod_filter]
  simp

theorem alternant_pieri (m : Fin n → ℤ) (r : ℕ) :
    minusculeEulerCoefficient α r * alternant α m =
    ∑ J : StripSet (n := n) r, alternant α (m+stepTuple J.val) := by
  classical
  let E := minusculeEulerCoefficient α r
  let c (σ : Equiv.Perm (Fin n)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  let term (σ : Equiv.Perm (Fin n)) (x : Fin n → ℤ) : ℂ :=
    c σ * ∏ i, (α (σ i) : ℂ)^x i
  have hd (x : Fin n → ℤ) : alternant α x = ∑ σ : Equiv.Perm (Fin n), term σ x :=
    Matrix.det_apply' _
  change E * alternant α m = _
  calc
    _ = ∑ σ, E * term σ m := by rw [hd,Finset.mul_sum]
    _ = ∑ σ, ∑ J : StripSet (n := n) r, term σ (m+stepTuple J.val) := by
      apply Finset.sum_congr rfl
      intro σ _
      have hterm (J : StripSet (n := n) r) : term σ (m+stepTuple J.val) =
          term σ m * (∏ i ∈ J.val, (α (σ i) : ℂ)) := by
        unfold term
        rw [mul_assoc]
        exact congrArg (c σ * ·) (product_add_step α σ m J.val)
      simp only [hterm]
      rw [← Finset.mul_sum,coeff_subset_after_perm α σ r]
      exact mul_comm _ _
    _ = ∑ J : StripSet (n := n) r, ∑ σ, term σ (m+stepTuple J.val) := Finset.sum_comm
    _ = _ := by simp only [hd]

theorem centeredAlternant_pieri (m : Fin n → ℤ) (r : ℕ) :
    minusculeEulerCoefficient α r * centeredAlternant α m =
    ∑ J : StripSet (n := n) r, centeredAlternant α (m+stepTuple J.val) := by
  unfold centeredAlternant
  rw [alternant_pieri]
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  abel

theorem centeredAlternant_add_eq_zero_of_ascent (m : Fin n → ℤ) (hm : Antitone m)
    (J : Finset (Fin n)) {i j : Fin n} (h : i.val+1=j.val)
    (ha : (m+stepTuple J) i < (m+stepTuple J) j) :
    centeredAlternant α (m+stepTuple J) = 0 := by
  have hij : i < j := by change i.val < j.val; omega
  have hm' := hm hij.le
  have hs (x : Fin n) : 0 ≤ stepTuple J x ∧ stepTuple J x ≤ 1 := by
    by_cases hx : x ∈ J <;> simp [stepTuple,hx]
  change m i + stepTuple J i < m j + stepTuple J j at ha
  have he : ((m + stepTuple J)+staircase (n := n)) i = ((m+stepTuple J)+staircase (n := n)) j := by
    simp only [Pi.add_apply,staircase_eq]
    have hi' := hs i
    have hj' := hs j
    omega
  apply Matrix.det_zero_of_column_eq hij.ne
  intro x
  change (α x : ℂ)^(((m+stepTuple J)+staircase (n := n)) i) =
    (α x : ℂ)^(((m+stepTuple J)+staircase (n := n)) j)
  rw [he]

end AlternantPart

section SchurShapePart

open Arith Intertwining Whittaker.Genericity Matrix CasselmanAlgebra

local notation "ev" => MvPolynomial.eval (fun i => (α i : ℂ))

def castShape (p : Fin n → ℕ) (i : Fin n) : ℤ := p i

private theorem castShape_zero : castShape (n := n) 0 = 0 := by
  funext i
  rfl

private theorem castShape_addStrip (s : Fin n → ℕ) (I : Finset (Fin n)) :
    castShape (addStrip s I) = castShape s + stepTuple I := by
  funext i
  by_cases hi : i ∈ I <;> simp [castShape,addStrip,stepTuple,hi]

private theorem castShape_antitone (s : Fin n → ℕ) : Antitone (castShape s) ↔ Antitone s := by
  constructor
  · intro h i j hij
    exact Int.ofNat_le.mp (h hij)
  · intro h i j hij
    exact Int.ofNat_le.mpr (h hij)

private theorem eval_elem_eq_Euler (r : ℕ) :
    ev (MvPolynomial.esymm (Fin n) ℂ r) = minusculeEulerCoefficient α r := by
  rw [minusculeEulerCoefficient_eq_sum]
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]

/-- The numerical bialternant identity before division. -/
theorem schurTriangular_bialternant (s : SchurPartition n) :
    centeredAlternant α (castShape s.val) = centeredAlternant α 0 * ev (schurTriangular s) := by
  classical
  let F (p : Fin n → ℕ) := if Antitone p then centeredAlternant α (castShape p) else 0
  have hzero (p : Fin n → ℕ) (hp : ¬ Antitone p) : F p = 0 := ite_eq_right hp
  have hP (p : Fin n → ℕ) (hp : Antitone p) (J : Finset (Fin n)) :
      ev (MvPolynomial.esymm (Fin n) ℂ J.card) * F p =
        ∑ I : StripSet (n := n) J.card, F (addStrip p I.val) := by
    rw [eval_elem_eq_Euler,show F p = centeredAlternant α (castShape p) from ite_eq_left hp,
      centeredAlternant_pieri]
    apply Finset.sum_congr rfl
    intro I _
    rw [← castShape_addStrip]
    by_cases hI : Antitone (addStrip p I.val)
    · exact (ite_eq_left hI).symm
    · rw [hzero _ hI,castShape_addStrip]
      have hn : ¬ Antitone (castShape p + stepTuple I.val) := by
        rw [← castShape_addStrip,castShape_antitone]
        exact hI
      by_contra hval
      have hstep (i j : Fin n) (hij : IsSimpleRoot i j) :
          (castShape p + stepTuple I.val) j ≤ (castShape p + stepTuple I.val) i := by
        by_contra hh
        exact hval (centeredAlternant_add_eq_zero_of_ascent α (castShape p)
          ((castShape_antitone _).mpr hp) I.val hij (lt_of_not_ge hh))
      apply hn
      cases n with
      | zero => exact fun i => Fin.elim0 i
      | succ n =>
        exact Fin.antitone_iff_succ_le.mpr (fun i => hstep i.castSucc i.succ rfl)
  have hh := eq_eval_schurTriangular_of_pieri (fun i => (α i : ℂ)) F hzero hP s
  have hs : F s.val = centeredAlternant α (castShape s.val) := ite_eq_left s.property
  have h0 : F 0 = centeredAlternant α 0 := by
    change (if Antitone (0 : Fin n → ℕ) then centeredAlternant α (castShape 0) else 0) = _
    rw [ite_eq_left (by intro i j hij; exact le_rfl),castShape_zero]
  rw [hs,h0] at hh
  exact hh

/-- The usual alternant determinant before evaluation at a tuple. -/
def polynomialAlternant (m : Fin n → ℕ) : MvPolynomial (Fin n) ℂ :=
  (Matrix.of fun i j : Fin n => MvPolynomial.X i ^ (m j + descentExponents j)).det

private theorem eval_polynomialAlternant (m : Fin n → ℕ) :
    ev (polynomialAlternant m) = centeredAlternant α (castShape m) := by
  unfold polynomialAlternant centeredAlternant alternant
  rw [RingHom.map_det]
  congr 1
  ext i j
  change ev (MvPolynomial.X i ^ (m j + descentExponents j)) =
    (α i : ℂ)^(castShape m j + staircase j)
  rw [map_pow,MvPolynomial.eval_X,← zpow_natCast]
  simp [castShape,staircase,Nat.cast_add]

theorem schurTriangular_polynomial_bialternant (s : SchurPartition n) :
    polynomialAlternant s.val = polynomialAlternant 0 * schurTriangular s := by
  apply MvPolynomial.funext_set (fun _ : Fin n => {x : ℂ | ‖x‖=1})
    (fun _ => infinite_unit_circle)
  intro x hx
  let a (i : Fin n) : ℂˣ := Units.mk0 (x i) (by
    have hi : ‖x i‖ = 1 := hx i (Set.mem_univ _)
    intro h
    simp [h] at hi)
  change MvPolynomial.eval (fun i => (a i : ℂ)) (polynomialAlternant s.val) =
    MvPolynomial.eval (fun i => (a i : ℂ)) (polynomialAlternant 0*schurTriangular s)
  rw [map_mul,eval_polynomialAlternant,eval_polynomialAlternant,castShape_zero]
  exact schurTriangular_bialternant a s

theorem polynomialAlternant_zero_ne_zero :
    polynomialAlternant (0 : Fin n → ℕ) ≠ 0 := by
  let V := Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℂ)
  have hM : Matrix.of (fun i j : Fin n => MvPolynomial.X i ^ ((0 : Fin n → ℕ) j + descentExponents j)) =
      V.submatrix id Fin.revPerm := by
    ext i j : 1
    simp [V,Matrix.vandermonde,descentExponents,Fin.val_rev,Nat.sub_sub,Nat.add_comm]
  rw [polynomialAlternant,hM,Matrix.det_permute']
  have hV : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr MvPolynomial.X_injective
  exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign (Fin.revPerm (n := n))).ne_zero) hV

/-- The standard Schur polynomial: the unique polynomial quotient of
the alternant of the partition by the staircase alternant. -/
def schurPolynomial (s : SchurPartition n) : MvPolynomial (Fin n) ℂ :=
  Classical.choose (show ∃ p, polynomialAlternant s.val = polynomialAlternant 0 * p from
    ⟨schurTriangular s,schurTriangular_polynomial_bialternant s⟩)

theorem schurPolynomial_bialternant (s : SchurPartition n) :
    polynomialAlternant s.val = polynomialAlternant 0 * schurPolynomial s :=
  Classical.choose_spec (show ∃ p, polynomialAlternant s.val = polynomialAlternant 0 * p from
    ⟨schurTriangular s,schurTriangular_polynomial_bialternant s⟩)

theorem schurPolynomial_eq_triangular (s : SchurPartition n) :
    schurPolynomial s = schurTriangular s :=
  mul_left_cancel₀ polynomialAlternant_zero_ne_zero
    ((schurPolynomial_bialternant s).symm.trans (schurTriangular_polynomial_bialternant s))

/-- The intrinsic spherical Whittaker value has the Schur formula on
every polynomial dominant weight, directly from the native Hecke
recurrence, with no principal-series realization or nonzero Euler factor. -/
theorem IsSphericalWhittaker.schur_shape {ψ : Nv→*ℂˣ} {W : FinitePlaceGL n v→ℂ}
    (hW : IsSphericalWhittaker v ψ W) (hψ : IsConductorZero v ψ)
    (hEigen : HasMinusculeEigenvalues v α W) (s : SchurPartition n) :
    normalizedEigenTorusValue v W (castShape s.val) =
      normalizedEigenTorusValue v W 0 * ev (schurTriangular s) := by
  classical
  let F (p : Fin n → ℕ) := normalizedEigenTorusValue v W (castShape p)
  have hzero (p : Fin n → ℕ) (hp : ¬ Antitone p) : F p = 0 :=
    hW.normalized_non_dominant v hψ _ (hp ∘ (castShape_antitone p).mp)
  have hP (p : Fin n → ℕ) (hp : Antitone p) (J : Finset (Fin n)) :
      ev (MvPolynomial.esymm (Fin n) ℂ J.card) * F p =
        ∑ I : StripSet (n := n) J.card, F (addStrip p I.val) := by
    rw [eval_elem_eq_Euler]
    change _ * normalizedEigenTorusValue v W (castShape p) = _
    rw [hW.pieri v α hψ hEigen _ ((castShape_antitone p).mpr hp) J]
    apply Finset.sum_congr rfl
    intro I _
    change _ = normalizedEigenTorusValue v W (castShape (addStrip p I.val))
    rw [castShape_addStrip]
  have hh := eq_eval_schurTriangular_of_pieri (fun i => (α i : ℂ)) F hzero hP s
  change F s.val = _
  rw [show F 0 = normalizedEigenTorusValue v W 0 from
    congrArg (normalizedEigenTorusValue v W) castShape_zero] at hh
  exact hh

/-- The actual normalized dominant value satisfies the Schur formula. -/
theorem normalizedTorusValue_schur_shape (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (s : SchurPartition n) :
    normalizedTorusValue v α ψ hψ.smoothGeneric (castShape s.val) =
      normalizedTorusValue v α ψ hψ.smoothGeneric 0 * ev (schurTriangular s) :=
  (sphericalWhittaker_isSpherical v α ψ hψ.smoothGeneric).schur_shape v α hψ
    (sphericalWhittaker_hasMinusculeEigenvalues v α ψ hψ.smoothGeneric) s

end SchurShapePart

end

end Spherical
