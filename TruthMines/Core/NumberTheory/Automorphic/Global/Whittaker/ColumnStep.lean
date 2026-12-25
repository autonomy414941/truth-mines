/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.PatternProduct

/-!
# The ordinary and the constant Fourier coefficients of one column

The zero coefficient is identified with an integral of the actual maximal
parabolic constant term, with no change of the rational subgroup or choice of
adelic Haar normalization.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open Matrix _root_.MeasureTheory NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

variable {n : ℕ} {K : Type*} [Field K] [NumberField K]

/-- The adopted global generic character on a root subgroup of the full
unipotent. -/
def radicalGenericCharacter (p : Pattern n) (hp : p.grp (Adele K) ≤ Gn.N n (Adele K)) :
    p.grp (Adele K) →* ℂˣ :=
  (globalGenericChar n K).comp (Subgroup.inclusion hp)

theorem continuous_radicalGenericCharacter (p : Pattern n)
    (hp : p.grp (Adele K) ≤ Gn.N n (Adele K)) :
    Continuous (radicalGenericCharacter p hp) :=
  (continuous_globalGenericChar n K).comp (continuous_subtype_val.subtype_mk _)

theorem radicalGenericCharacter_rational (p : Pattern n)
    (hp : p.grp (Adele K) ≤ Gn.N n (Adele K)) (z : p.grp (Adele K))
    (hz : z ∈ PatternUnipotent.rationalSubgroup p K) : radicalGenericCharacter p hp z = 1 := by
  obtain ⟨q, hqval⟩ := (mem_patternRational_iff_ambient_rational p z).mp hz
  have hq : (Pattern.full n).Fits q.val := by
    intro i j hij
    apply (algebraMap K (Adele K)).injective
    have hval := ((Subgroup.inclusion hp z).property hij)
    change z.val i j = _ at hval
    rw [← hqval] at hval
    change (rationalGL n K q) i j = (1 : Matrix (Fin n) (Fin n) (Adele K)) i j at hval
    rw [show (rationalGL n K q) i j = algebraMap K (Adele K) (q i j) by rfl] at hval
    rw [hval]
    by_cases he : i = j <;> simp [Matrix.one_apply, he]
  have he : Subgroup.inclusion hp z =
      PatternUnipotent.embedRational (Pattern.full n) K ⟨q, hq⟩ := Subtype.ext hqval.symm
  change globalGenericChar n K (Subgroup.inclusion hp z) = 1
  rw [he, globalGenericChar_embedRational]

/-- Weighted integral on the chosen exact domain of an actual radical. -/
def radicalPeriod (p : Pattern n) (χ : p.grp (Adele K) →* ℂˣ)
    (φ : AdelicGL n K → ℂ) (g : AdelicGL n K) : ℂ :=
  ∫ u in PatternUnipotent.fundamentalDomain p K,
    φ (u.val * g) * ((χ u)⁻¹ : ℂˣ).val ∂PatternUnipotent.adelicHaar p K

/-- The two weights under split-quotient Fubini are the exact restrictions
of the original character. -/
theorem PatternSplit.radicalPeriod_eq_iterated {p a b : Pattern n} (h : PatternSplit p a b)
    (χ : p.grp (Adele K) →* ℂˣ) (hχ : Continuous χ)
    (hχ_rat : ∀ u ∈ PatternUnipotent.rationalSubgroup p K, χ u = 1)
    {φ : AdelicGL n K → ℂ} (hc : Continuous φ) (hr : IsLeftRationalGLInvariant φ)
    (g : AdelicGL n K) :
    radicalPeriod p χ φ g =
      ∫ y in PatternUnipotent.fundamentalDomain b K,
        radicalPeriod a (χ.comp (patternInclusion a p h.left_le)) φ (y.val * g) *
          ((χ (h.lift (Adele K) y))⁻¹ : ℂˣ).val ∂PatternUnipotent.adelicHaar b K := by
  let f := fun u : p.grp (Adele K) => φ (u.val * g) * ((χ u)⁻¹ : ℂˣ).val
  have hfc : Continuous f :=
    (hc.comp (continuous_subtype_val.mul continuous_const)).mul
      (Units.continuous_val.comp hχ.inv)
  have hfr (z : PatternUnipotent.rationalSubgroup p K) (u : p.grp (Adele K)) :
      f (z.val * u) = f u := by
    have hleft : φ (z.val.val * (u.val * g)) = φ (u.val * g) := by
      obtain ⟨q, hq⟩ := (mem_patternRational_iff_ambient_rational p z.val).mp z.property
      rw [← hq, hr]
    change φ ((z.val.val * u.val) * g) * ((χ (z.val * u))⁻¹ : ℂˣ).val = _
    rw [mul_assoc, hleft, map_mul, hχ_rat _ z.property, one_mul]
  change (∫ u in PatternUnipotent.fundamentalDomain p K, f u ∂_) = _
  rw [h.setIntegral_fundamentalDomain f hfc hfr]
  have he (y : b.grp (Adele K)) :
      (∫ x in PatternUnipotent.fundamentalDomain a K,
          f (h.blockHomeomorph (x, y)) ∂PatternUnipotent.adelicHaar a K) =
        radicalPeriod a (χ.comp (patternInclusion a p h.left_le)) φ (y.val * g) *
          ((χ (h.lift (Adele K) y))⁻¹ : ℂˣ).val := by
    unfold radicalPeriod
    rw [← integral_mul_const]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    have hm : h.blockHomeomorph (x, y) =
        patternInclusion a p h.left_le x * h.lift (Adele K) y := rfl
    dsimp only [f, MonoidHom.comp_apply]
    rw [h.blockHomeomorph_val, mul_assoc, hm, map_mul, _root_.mul_inv_rev, Units.val_mul]
    simpa only [mul_assoc] using congrArg (fun z : ℂ => φ (x.val * (y.val * g)) * z) (mul_comm _ _)
  simp only [he]

/-- Removing the character makes the period the actual constant term. -/
theorem radicalPeriod_one (p : Pattern n) (φ : AdelicGL n K → ℂ) (g : AdelicGL n K) :
    radicalPeriod p 1 φ g = PatternUnipotent.constantTerm p φ g := by
  simp [radicalPeriod, PatternUnipotent.constantTerm]

/-- Generic character of the partial radical. -/
def afterColumnsPhase (n r : ℕ) (K : Type*) [Field K] [NumberField K] :
    (afterColumns n r).grp (Adele K) →* ℂˣ :=
  radicalGenericCharacter _ (afterColumns_le_full r (Adele K))

theorem singleColumn_le_full (n r : ℕ) (R : Type*) [CommRing R] :
    (singleColumn n r).grp R ≤ Gn.N n R := by
  intro u hu i j hij
  exact hu fun h => hij ((singleColumn_lt r i j).mp h).1

/-- Generic character restricted to the isolated column. -/
def singleColumnPhase (n r : ℕ) (K : Type*) [Field K] [NumberField K] :
    (singleColumn n r).grp (Adele K) →* ℂˣ :=
  radicalGenericCharacter _ (singleColumn_le_full n r (Adele K))

theorem tailUnipotent_le_full (n r : ℕ) (R : Type*) [CommRing R] :
    (tailUnipotent n r).grp R ≤ Gn.N n R := by
  intro u hu i j hij
  exact hu fun h => hij ((tailUnipotent_lt r i j).mp h).2

/-- The partial phase with the first column's simple root omitted. As it is
pulled back from the full lower-right block, this is a genuine character. -/
def tailPhase (n r : ℕ) (K : Type*) [Field K] [NumberField K] :
    (afterColumns n r).grp (Adele K) →* ℂˣ :=
  (radicalGenericCharacter _ (tailUnipotent_le_full n r (Adele K))).comp
    ((afterColumns_tail_split n r).project (Adele K))

theorem tailPhase_continuous (n r : ℕ) (K : Type*) [Field K] [NumberField K] :
    Continuous (tailPhase n r K) :=
  (continuous_radicalGenericCharacter _ _).comp
    (afterColumns_tail_split n r).continuous_project

theorem tailPhase_rational (n r : ℕ) (u : (afterColumns n r).grp (Adele K))
    (hu : u ∈ PatternUnipotent.rationalSubgroup (afterColumns n r) K) :
    tailPhase n r K u = 1 :=
  radicalGenericCharacter_rational _ _ _ ((afterColumns_tail_split n r).project_rational u hu)

theorem tailPhase_leftColumn (n r : ℕ) :
    (tailPhase n r K).comp
      (patternInclusion _ _ (afterColumns_singleColumn_split n r).left_le) =
      afterColumnsPhase n (r + 1) K := by
  apply MonoidHom.ext
  intro u
  apply Units.ext
  simp only [tailPhase, afterColumnsPhase, radicalGenericCharacter,
    MonoidHom.comp_apply, globalGenericChar_val]
  congr 1
  unfold globalSimpleRootSum
  apply Finset.sum_congr rfl
  intro i _
  let row : Fin n := ⟨i.val, by omega⟩
  let col : Fin n := ⟨i.val + 1, by omega⟩
  change (retainPatternGL (tailUnipotent n r) u.val).val row col = u.val row col
  rw [retainPatternGL_val]
  by_cases hr : r ≤ i.val
  · have ht : (tailUnipotent n r).lt row col :=
      (tailUnipotent_lt r row col).mpr ⟨hr, by change i.val < i.val + 1; omega⟩
    simp only [retainPattern, ite_eq_left ht]
  · have hb : ¬ (tailUnipotent n r).lt row col :=
      fun h => hr ((tailUnipotent_lt r row col).mp h).1
    have ha : ¬ (afterColumns n (r + 1)).lt row col := by
      intro h
      have hv : r + 1 ≤ i.val + 1 := ((afterColumns_lt (r + 1) row col).mp h).2
      omega
    rw [u.property ha]
    simp only [retainPattern, ite_eq_right hb]

theorem tailPhase_rightColumn (n r : ℕ) (u : (singleColumn n r).grp (Adele K)) :
    tailPhase n r K ((afterColumns_singleColumn_split n r).lift (Adele K) u) = 1 := by
  let h := afterColumns_tail_split n r
  let y := (afterColumns_singleColumn_split n r).lift (Adele K) u
  have hy : y ∈ (h.project (Adele K)).ker := by
    apply (h.mem_project_ker y).mpr
    intro i j hij
    apply u.property
    intro hu
    have h1 : i.val < j.val := ((singleColumn_lt r i j).mp hu).1
    have h2 := ((singleColumn_lt r i j).mp hu).2
    exact hij ((maximalParabolicPattern_lt i j).mpr ⟨by omega, h2.ge⟩)
  change radicalGenericCharacter _ _ (h.project (Adele K) y) = 1
  rw [MonoidHom.mem_ker.mp hy, map_one]

theorem tailPhase_leftRadical (n r : ℕ) :
    (tailPhase n r K).comp (patternInclusion _ _ (afterColumns_tail_split n r).left_le) = 1 := by
  apply MonoidHom.ext
  intro u
  let h := afterColumns_tail_split n r
  let y := patternInclusion _ _ h.left_le u
  have hy : y ∈ (h.project (Adele K)).ker := (h.mem_project_ker y).mpr u.property
  change radicalGenericCharacter _ _ (h.project (Adele K) y) = 1
  rw [MonoidHom.mem_ker.mp hy, map_one]

/-- The adjacent Whittaker period is the Fourier coefficient at the one
selected nonzero column character. -/
theorem columnWhittakerPeriod_eq_weighted_column (r : ℕ) {φ : AdelicGL n K → ℂ}
    (hφ : Continuous φ) (hr : IsLeftRationalGLInvariant φ) (g : AdelicGL n K) :
    columnWhittakerPeriod r φ g =
      ∫ y in PatternUnipotent.fundamentalDomain (singleColumn n r) K,
        columnWhittakerPeriod (r + 1) φ (y.val * g) * ((singleColumnPhase n r K y)⁻¹ : ℂˣ).val
          ∂PatternUnipotent.adelicHaar (singleColumn n r) K := by
  exact (afterColumns_singleColumn_split n r).radicalPeriod_eq_iterated
    (afterColumnsPhase n r K) (continuous_radicalGenericCharacter _ _)
    (radicalGenericCharacter_rational _ _) hφ hr g

/-- The zero Fourier coefficient of the column period vanishes by genuine
cuspidality. Fubini for the column and tail splittings uses the identical
twisted integral on the identical rational quotient. -/
theorem columnWhittakerPeriod_zero_column (r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n)
    {φ : AdelicGL n K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ) (g : AdelicGL n K) :
    (∫ y in PatternUnipotent.fundamentalDomain (singleColumn n r) K,
      columnWhittakerPeriod (r + 1) φ (y.val * g)
        ∂PatternUnipotent.adelicHaar (singleColumn n r) K) = 0 := by
  have hc := (afterColumns_singleColumn_split n r).radicalPeriod_eq_iterated
    (tailPhase n r K) (tailPhase_continuous n r K) (tailPhase_rational n r)
    hφ.continuous hφ.left_invariant g
  simp only [tailPhase_leftColumn, tailPhase_rightColumn, inv_one, Units.val_one, mul_one] at hc
  change radicalPeriod (afterColumns n r) (tailPhase n r K) φ g =
    (∫ y in PatternUnipotent.fundamentalDomain (singleColumn n r) K,
      columnWhittakerPeriod (r + 1) φ (y.val * g)
        ∂PatternUnipotent.adelicHaar (singleColumn n r) K) at hc
  rw [← hc]
  have hr := (afterColumns_tail_split n r).radicalPeriod_eq_iterated
    (tailPhase n r K) (tailPhase_continuous n r K) (tailPhase_rational n r)
    hφ.continuous hφ.left_invariant g
  simp only [tailPhase_leftRadical, radicalPeriod_one,
    hφ.maximalConstantTerm_eq_zero hr1 hrn, zero_mul, integral_zero] at hr
  exact hr

end TruthMines.Core.NumberTheory.Automorphic.Global
