/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.GeneralLinear.Unitriangular
public import TruthMines.Core.NumberTheory.Automorphic.Global.WhittakerPeriod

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

/-- Keep the root coordinates of one pattern and replace every other
entry by the corresponding identity entry. The underlying matrix does
not depend on any chosen basis of the group. -/
def retainPattern {R : Type*} [CommRing R] (p : Pattern n)
    (G : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if p.lt i j then G i j else (1 : Matrix (Fin n) (Fin n) R) i j

section ActualPeriod

open _root_.MeasureTheory NumberField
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

/-- Inclusion of a root pattern in a larger one inside the same
matrix group. -/
def patternInclusion {R : Type*} [CommRing R] (p q : Pattern n)
    (hpq : ∀ i j, p.lt i j → q.lt i j) : p.grp R →* q.grp R :=
  Subgroup.inclusion fun _g hg i j hn => hg (fun hp => hn (hpq i j hp))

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
