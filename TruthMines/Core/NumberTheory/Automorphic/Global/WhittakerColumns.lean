/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.GeneralLinear.Unitriangular
public import TruthMines.Core.NumberTheory.Automorphic.Global.WhittakerPeriod
import Mathlib.Tactic.NoncommRing

/-!
# The actual block-radical columns and partial Whittaker periods

Part of the all-rank adelic cuspidal Whittaker reconstruction.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear

variable {n : ℕ}

/-- The actual unipotent radical of the standard block parabolic with
block sizes (r, 1, ..., 1). Its root coordinates are precisely the columns at or after r. -/
def afterColumns (n r : ℕ) : Pattern n :=
  Pattern.ofLT (fun i : Fin n => if i.val < r then 0 else i.val-r+1)

theorem afterColumns_lt (r : ℕ) (i j : Fin n) :
    (afterColumns n r).lt i j ↔ i < j ∧ r ≤ j.val := by
  simp only [afterColumns,Pattern.ofLT_lt,Fin.lt_def]
  split_ifs with hi hj hj <;> omega

theorem afterColumns_one (n : ℕ) : afterColumns n 1 = Pattern.full n := by
  apply Pattern.ext_lt
  intro i j
  rw [afterColumns_lt,Pattern.full_lt,Fin.lt_def]
  omega

theorem afterColumns_empty (i j : Fin n) : ¬(afterColumns n n).lt i j := by
  rw [afterColumns_lt]
  exact fun h => (Nat.not_le_of_gt j.isLt) h.2

/-- The single column radical used in one downward Fourier step. -/
def singleColumn (n r : ℕ) : Pattern n where
  lt i j := i < j ∧ j.val = r
  irrefl _ h := lt_irrefl _ h.1
  trans := by
    intro i j k h h'
    have hl : j.val < k.val := h'.1
    exact ((ne_of_lt hl) (h.2.trans h'.2.symm)).elim

@[simp] theorem singleColumn_lt (r : ℕ) (i j : Fin n) :
    (singleColumn n r).lt i j ↔ i < j ∧ j.val = r := .rfl

theorem afterColumns_step (r : ℕ) (i j : Fin n) :
    (afterColumns n r).lt i j ↔ (afterColumns n (r+1)).lt i j ∨ (singleColumn n r).lt i j := by
  rw [afterColumns_lt,afterColumns_lt,singleColumn_lt]
  omega

private theorem no_cross_nextColumn (r : ℕ) {i j k : Fin n}
    (h : (afterColumns n (r+1)).lt i j) : ¬ (singleColumn n r).lt j k := by
  rw [afterColumns_lt] at h
  rw [singleColumn_lt]
  intro e
  have he : j.val < k.val := e.1
  omega

/-- The upper unipotent subgroup wholly in the complementary bottom block. -/
def tailUnipotent (n r : ℕ) : Pattern n where
  lt i j := r ≤ i.val ∧ i < j
  irrefl _ h := lt_irrefl _ h.2
  trans h h' := ⟨h.1,h.2.trans h'.2⟩

@[simp] theorem tailUnipotent_lt (r : ℕ) (i j : Fin n) :
    (tailUnipotent n r).lt i j ↔ r ≤ i.val ∧ i < j := .rfl

theorem afterColumns_block_split (r : ℕ) (i j : Fin n) :
    (afterColumns n r).lt i j ↔ (i.val < r ∧ r ≤ j.val) ∨ (tailUnipotent n r).lt i j := by
  rw [afterColumns_lt,tailUnipotent_lt,Fin.lt_def]
  omega

theorem headRadical_has_no_twisted_simpleRoot (r : ℕ) {i j : Fin n}
    (h : i.val < r ∧ r ≤ j.val) (hij : i.val+1 = j.val) :
    j.val = r := by
  omega

/-- The normalization in the phase of the reduced column step is exact:
the ordered factors append the previous column, without a shear. -/
theorem mul_nextColumn_coordinates {R : Type*} [CommRing R] (r : ℕ)
    (A B : Matrix (Fin n) (Fin n) R)
    (hA : (afterColumns n (r+1)).Fits A) (hB : (singleColumn n r).Fits B) :
    A*B = A+B-1 := by
  have hz : (A-1)*(B-1) = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Matrix.sub_apply]
    by_cases h : (afterColumns n (r+1)).lt i k
    · rw [hB (no_cross_nextColumn r h),sub_self,mul_zero]
    · rw [hA h,sub_self,zero_mul]
  calc
    A*B = ((A-1)+1)*((B-1)+1) := by simp
    _ = (A-1)*(B-1)+(A-1)+(B-1)+1 := by noncomm_ring
    _ = A+B-1 := by rw [hz]; abel

/-- Keep the root coordinates of one pattern and replace every other
entry by the corresponding identity entry. The underlying matrix does
not depend on any chosen basis of the group. -/
def retainPattern {R : Type*} [CommRing R] (p : Pattern n)
    (G : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if p.lt i j then G i j else (1 : Matrix (Fin n) (Fin n) R) i j

theorem fits_retainPattern {R : Type*} [CommRing R] (p : Pattern n)
    (G : Matrix (Fin n) (Fin n) R) : p.Fits (retainPattern p G) := by
  intro i j h
  simp [retainPattern,h]

/-- Ordered column peeling for the two actual root subgroups of
`Q_r`, not a decomposition of an unrelated coordinate model. -/
theorem retainPattern_column_factorization {R : Type*} [CommRing R] (r : ℕ)
    (U : Matrix (Fin n) (Fin n) R) (hU : (afterColumns n r).Fits U) :
    retainPattern (afterColumns n (r+1)) U * retainPattern (singleColumn n r) U = U := by
  rw [mul_nextColumn_coordinates r _ _ (fits_retainPattern _ _) (fits_retainPattern _ _)]
  ext i j
  change (retainPattern (afterColumns n (r+1)) U i j + retainPattern (singleColumn n r) U i j -
    (1 : Matrix (Fin n) (Fin n) R) i j) = U i j
  by_cases ha : (afterColumns n (r+1)).lt i j
  · have hb : ¬(singleColumn n r).lt i j := by
      rw [afterColumns_lt] at ha
      rw [singleColumn_lt]
      omega
    simp only [retainPattern,ite_eq_left ha,ite_eq_right hb,add_sub_cancel_right]
  · by_cases hb : (singleColumn n r).lt i j
    · simp only [retainPattern,ite_eq_right ha,ite_eq_left hb,add_sub_cancel_left]
    · have h : ¬(afterColumns n r).lt i j := by
        rw [afterColumns_step]
        exact not_or.mpr ⟨ha,hb⟩
      simp only [retainPattern,ite_eq_right ha,ite_eq_right hb,hU h,add_sub_cancel_right]

/-- The previous physical column is additive in the restricted group;
the extra matrix-product terms vanish exactly. -/
theorem mul_column_entry_of_afterColumns {R : Type*} [CommRing R] (r : ℕ)
    {U V : Matrix (Fin n) (Fin n) R} (hU : (afterColumns n r).Fits U)
    (hV : (afterColumns n r).Fits V) (i j : Fin n) (hij : i < j) (hj : j.val = r) :
    (U*V) i j = U i j + V i j := by
  have h : (afterColumns n r).lt i j := (afterColumns_lt r i j).mpr ⟨hij,hj.ge⟩
  rw [hU.mul_apply_of_lt hV h]
  have hb : (afterColumns n r).between i j = ∅ := by
    ext k
    constructor
    · intro hk
      have hp := (Pattern.mem_between _ _ _ _).mp hk
      have hk₁ := (afterColumns_lt r i k).mp hp.1
      have hk₂ := (afterColumns_lt r k j).mp hp.2
      have hlt : k.val < j.val := hk₂.1
      have hge : r ≤ k.val := hk₁.2
      exfalso
      omega
    · simp
  rw [hb,Finset.sum_empty,add_zero]



section ActualPeriod

open MeasureTheory NumberField
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K]

/-- Retention of a pattern acts on the actual general linear group
by the adopted root coordinate construction. -/
def retainPatternGL {R : Type*} [CommRing R] (q : Pattern n)
    (g : Gn n R) : q.grp R :=
  PatternUnipotent.grpOfCoords q (fun k => g k.1.1 k.1.2)

theorem retainPatternGL_val {R : Type*} [CommRing R] (q : Pattern n) (g : Gn n R) :
    (retainPatternGL q g).val.val = retainPattern q g.val := by
  apply Matrix.ext
  intro i j
  by_cases h : q.lt i j
  · rw [retainPatternGL,PatternUnipotent.grpOfCoords_apply_of_lt q _ h]
    simp only [retainPattern,ite_eq_left h]
  · rw [(retainPatternGL q g).property h]
    simp only [retainPattern,ite_eq_right h]

/-- A coordinate projection is multiplicative if the retained roots
contain every intermediate root in the larger pattern for each
retained entry. Both the one-column and the bottom-block projections
satisfy this condition. -/
def retainPatternHom {R : Type*} [CommRing R] (p q : Pattern n)
    (hqp : ∀ i j, q.lt i j → p.lt i j)
    (hBetween : ∀ i j k, q.lt i j → p.lt i k → p.lt k j → q.lt i k ∧ q.lt k j) :
    p.grp R →* q.grp R where
  toFun g := retainPatternGL q g.val
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact (retainPatternGL q (1 : Gn n R)).property.ext_mat q.fits_one fun i j h => by
      simp [retainPatternGL_val,retainPattern,h]
  map_mul' A B := by
    apply Subtype.ext
    apply Units.ext
    refine (retainPatternGL q (A*B).val).property.ext_mat
      ((retainPatternGL q A.val).property.mul (retainPatternGL q B.val).property) ?_
    intro i j h
    have hq : q.between i j = p.between i j := by
      ext k
      simp only [Pattern.mem_between]
      exact ⟨fun hk => ⟨hqp i k hk.1,hqp k j hk.2⟩,fun hk => hBetween i j k h hk.1 hk.2⟩
    change (retainPatternGL q (A.val*B.val)).val.val i j =
      ((retainPatternGL q A.val).val.val*(retainPatternGL q B.val).val.val) i j
    rw [(retainPatternGL q A.val).property.mul_apply_of_lt (retainPatternGL q B.val).property h,
      retainPatternGL_val,retainPatternGL_val,retainPatternGL_val]
    change (retainPattern q (A.val.val*B.val.val)) i j = _
    simp only [retainPattern,ite_eq_left h]
    rw [A.property.mul_apply_of_lt B.property (hqp i j h),← hq]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := (Pattern.mem_between q i j k).mp hk
    simp only [hk₁,hk₂,ite_eq_left]

theorem mem_patternRational_iff_ambient_rational (p : Pattern n) (u : p.grp (Adele K)) :
    u ∈ PatternUnipotent.rationalSubgroup p K ↔ u.val ∈ (rationalGL n K).range := by
  constructor
  · rintro ⟨γ,rfl⟩
    exact ⟨γ.val,rfl⟩
  · rintro ⟨γ,hγ⟩
    have hf : p.Fits γ.val := by
      intro i j hij
      apply (algebraMap K (Adele K)).injective
      calc
        algebraMap K (Adele K) (γ i j) =
            rationalGL n K γ i j := rfl
        _ = u.val i j := congrArg (fun g : AdelicGL n K => g i j) hγ
        _ = (1 : Matrix (Fin n) (Fin n) (Adele K)) i j := u.property hij
        _ = algebraMap K (Adele K) ((1 : Matrix (Fin n) (Fin n) K) i j) := by
          simp [Matrix.one_apply,apply_ite]
    have he : PatternUnipotent.embedRational p K (⟨γ,hf⟩ : p.grp K) = u :=
      Subtype.ext hγ
    exact ⟨⟨γ,hf⟩,he⟩

/-- The full previous-column projection in the actual radical. -/
def nextColumnProjection (n r : ℕ) (R : Type*) [CommRing R] :
    (afterColumns n r).grp R →* (singleColumn n r).grp R :=
  retainPatternHom _ _ (fun i j h => by
    obtain ⟨hij,hj⟩ := (singleColumn_lt r i j).mp h
    exact (afterColumns_lt r i j).mpr ⟨hij,hj.ge⟩)
    (fun i j k h ha hb => by
      have hj := ((singleColumn_lt r i j).mp h).2
      have hka := ((afterColumns_lt r i k).mp ha).2
      have hkb : k.val < j.val := ((afterColumns_lt r k j).mp hb).1
      exfalso
      omega)

/-- Projection to the full bottom unipotent block; its kernel consists
of the cross-block rows of the maximal parabolic radical. -/
def tailProjection (n r : ℕ) (R : Type*) [CommRing R] :
    (afterColumns n r).grp R →* (tailUnipotent n r).grp R :=
  retainPatternHom _ _ (fun i j h => by
    obtain ⟨hi,hij⟩ := (tailUnipotent_lt r i j).mp h
    exact (afterColumns_lt r i j).mpr ⟨hij,hi.trans hij.le⟩)
    (fun i j k h ha hb => by
      have hi := ((tailUnipotent_lt r i j).mp h).1
      have hik := ((afterColumns_lt r i k).mp ha).1
      have hkj := ((afterColumns_lt r k j).mp hb).1
      exact ⟨(tailUnipotent_lt r i k).mpr ⟨hi,hik⟩,
        (tailUnipotent_lt r k j).mpr ⟨hi.trans hik.le,hkj⟩⟩)

/-- Inclusion of a root pattern in a larger one inside the same
matrix group. -/
def patternInclusion {R : Type*} [CommRing R] (p q : Pattern n)
    (hpq : ∀ i j, p.lt i j → q.lt i j) : p.grp R →* q.grp R :=
  Subgroup.inclusion fun g hg i j hn => hg (fun hp => hn (hpq i j hp))

theorem retainPatternHom_rightInverse {R : Type*} [CommRing R] (p q : Pattern n)
    (hqp : ∀ i j, q.lt i j → p.lt i j)
    (hBetween : ∀ i j k, q.lt i j → p.lt i k → p.lt k j → q.lt i k ∧ q.lt k j) :
    Function.RightInverse (patternInclusion (R := R) q p hqp)
      (retainPatternHom p q hqp hBetween) := by
  intro g
  apply Subtype.ext
  apply Units.ext
  refine (retainPatternGL q g.val).property.ext_mat g.property ?_
  intro i j h
  rw [retainPatternGL_val]
  simp [retainPattern,h]

theorem mem_retainPatternHom_ker_iff_Fits {R : Type*} [CommRing R] (p q a : Pattern n)
    (hqp : ∀ i j, q.lt i j → p.lt i j)
    (hBetween : ∀ i j k, q.lt i j → p.lt i k → p.lt k j → q.lt i k ∧ q.lt k j)
    (hsplit : ∀ i j, p.lt i j ↔ a.lt i j ∨ q.lt i j)
    (hdisj : ∀ i j, a.lt i j → ¬q.lt i j) (g : p.grp R) :
    g ∈ (retainPatternHom p q hqp hBetween).ker ↔ a.Fits g.val.val := by
  constructor
  · intro hg i j ha
    by_cases hq : q.lt i j
    · have hh : retainPatternGL q g.val = 1 := hg
      have he := congrArg (fun v : q.grp R => v.val.val i j) hh
      simpa [retainPatternGL_val,retainPattern,hq] using he
    · exact g.property (fun hp => (hsplit i j).mp hp |>.elim ha hq)
  · intro ha
    change retainPatternGL q g.val = 1
    apply Subtype.ext
    apply Units.ext
    refine (retainPatternGL q g.val).property.ext_mat q.fits_one ?_
    intro i j hq
    rw [retainPatternGL_val]
    simpa [retainPattern,hq] using ha (fun h => hdisj i j h hq)

theorem mem_nextColumnProjection_ker {R : Type*} [CommRing R] (n r : ℕ)
    (g : (afterColumns n r).grp R) :
    g ∈ (nextColumnProjection n r R).ker ↔ (afterColumns n (r+1)).Fits g.val.val := by
  unfold nextColumnProjection
  apply mem_retainPatternHom_ker_iff_Fits
  · exact afterColumns_step r
  · intro i j h₁ h₂
    have h₁' := (afterColumns_lt (r+1) i j).mp h₁
    have h₂' := (singleColumn_lt r i j).mp h₂
    omega

theorem mem_tailProjection_ker {R : Type*} [CommRing R] (n r : ℕ)
    (g : (afterColumns n r).grp R) :
    g ∈ (tailProjection n r R).ker ↔ (maximalParabolicPattern n r).Fits g.val.val := by
  unfold tailProjection
  apply mem_retainPatternHom_ker_iff_Fits
  · intro i j
    rw [maximalParabolicPattern_lt]
    exact afterColumns_block_split r i j
  · intro i j h₁ h₂
    have h₁' := (maximalParabolicPattern_lt i j).mp h₁
    have h₂' := (tailUnipotent_lt r i j).mp h₂
    omega

/-- The coordinate projections above commute with scalar extension;
in particular they preserve the actual rational subgroups. -/
theorem retainPatternGL_map {R S : Type*} [CommRing R] [CommRing S]
    (q : Pattern n) (f : R →+* S) (g : Gn n R) :
    GeneralLinearGroup.map f (retainPatternGL q g).val =
      (retainPatternGL q (GeneralLinearGroup.map f g)).val := by
  apply GeneralLinearGroup.ext
  intro i j
  change f ((retainPatternGL q g).val.val i j) =
    (retainPatternGL q (GeneralLinearGroup.map f g)).val.val i j
  rw [retainPatternGL_val,retainPatternGL_val]
  by_cases h : q.lt i j
  · simp [retainPattern,h,GeneralLinearGroup.map]
  · simp only [retainPattern, ite_eq_right h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]





theorem afterColumns_le_full (r : ℕ) (R : Type*) [CommRing R] :
    (afterColumns n r).grp R ≤ Gn.N n R := by
  intro g hg i j hij
  exact hg fun hij' => hij ((afterColumns_lt r i j).mp hij').1

/-- The actual partial Whittaker integral over the canonical rational
domain for the block radical (r,1,…,1). The weight is the restriction of
the adopted global generic character, not a new choice of additive phase. -/
def columnWhittakerPeriod (r : ℕ) (φ : AdelicGL n K → ℂ) (g : AdelicGL n K) : ℂ :=
  let p := afterColumns n r
  let incl : p.grp (Adele K) →* Gn.N n (Adele K) :=
    Subgroup.inclusion (afterColumns_le_full r (Adele K))
  ∫ u in PatternUnipotent.fundamentalDomain p K,
    φ (u.val*g) * ((globalGenericChar n K (incl u))⁻¹ : ℂˣ).val
      ∂PatternUnipotent.adelicHaar p K

theorem columnWhittakerPeriod_eq_exactDomain (r : ℕ)
    {D : Set ((afterColumns n r).grp (Adele K))}
    (hD : IsFundamentalDomain (PatternUnipotent.rationalSubgroup (afterColumns n r) K) D
      (PatternUnipotent.adelicHaar (afterColumns n r) K))
    {φ : AdelicGL n K → ℂ} (hφ : IsLeftRationalGLInvariant φ) (g : AdelicGL n K) :
    columnWhittakerPeriod r φ g =
      ∫ u in D, φ (u.val*g) *
        ((globalGenericChar n K
          (Subgroup.inclusion (afterColumns_le_full r (Adele K)) u))⁻¹ : ℂˣ).val
        ∂PatternUnipotent.adelicHaar (afterColumns n r) K := by
  let p := afterColumns n r
  let iA : p.grp (Adele K) →* Gn.N n (Adele K) :=
    Subgroup.inclusion (afterColumns_le_full r (Adele K))
  let iK : p.grp K →* Gn.N n K := Subgroup.inclusion (afterColumns_le_full r K)
  unfold columnWhittakerPeriod
  refine (PatternUnipotent.isFundamentalDomain_fundamentalDomain p K).setIntegral_eq hD ?_
  rintro ⟨_,⟨γ,rfl⟩⟩ u
  have he : iA (PatternUnipotent.embedRational p K γ) =
      PatternUnipotent.embedRational (Pattern.full n) K (iK γ) := rfl
  change φ (((PatternUnipotent.embedRational p K γ).val*u.val)*g) *
      ((globalGenericChar n K (iA (PatternUnipotent.embedRational p K γ * u)))⁻¹ : ℂˣ).val =
        φ (u.val*g) * ((globalGenericChar n K (iA u))⁻¹ : ℂˣ).val
  rw [map_mul,he,map_mul,_root_.mul_inv_rev,globalGenericChar_embedRational,inv_one,mul_one]
  change φ (rationalGL n K γ.val * u.val * g) * _ = _
  rw [mul_assoc,hφ]

theorem columnWhittakerPeriod_mulRight (r : ℕ) (φ : AdelicGL n K → ℂ) (g h : AdelicGL n K) :
    columnWhittakerPeriod r (fun x => φ (x*h)) g = columnWhittakerPeriod r φ (g*h) := by
  simp [columnWhittakerPeriod,mul_assoc]

theorem columnWhittakerPeriod_end (φ : AdelicGL n K → ℂ) (g : AdelicGL n K) :
    columnWhittakerPeriod n φ g = φ g := by
  let p := afterColumns n n
  have hu (u : p.grp (Adele K)) : u = 1 := by
    apply Subtype.ext
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact u.property (afterColumns_empty i j)
  have hmass := PatternUnipotent.adelicHaar_fundamentalDomain_eq_one p
    (PatternUnipotent.isFundamentalDomain_fundamentalDomain p K)
  unfold columnWhittakerPeriod
  have he : (fun u : p.grp (Adele K) => φ (u.val*g) *
      ((globalGenericChar n K
        (Subgroup.inclusion (afterColumns_le_full n (Adele K)) u))⁻¹ : ℂˣ).val) =
      (fun _ : p.grp (Adele K) => φ g) := by
    funext u
    rw [hu u]
    simp only [OneMemClass.coe_one,one_mul,map_one,inv_one,Units.val_one,mul_one]
  change (∫ u in PatternUnipotent.fundamentalDomain p K, φ (u.val*g) *
      ((globalGenericChar n K
        (Subgroup.inclusion (afterColumns_le_full n (Adele K)) u))⁻¹ : ℂˣ).val
        ∂PatternUnipotent.adelicHaar p K) = φ g
  rw [he, integral_const]
  simp [Measure.real,hmass]


end ActualPeriod

end TruthMines.Core.NumberTheory.Automorphic.Global
