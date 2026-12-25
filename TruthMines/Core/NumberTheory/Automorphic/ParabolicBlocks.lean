/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.UnipotentCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
variable {n : ℕ} {R : Type*} [CommRing R] (b : Fin n→ℕ)

/-- The upper unitriangular subgroup inside the standard Levi block diagonal. -/
def internalPattern : Pattern n where
  lt i j := i<j ∧ b i=b j
  irrefl i h := lt_irrefl i h.1
  trans h₁ h₂ := ⟨lt_trans h₁.1 h₂.1,h₁.2.trans h₂.2⟩

theorem internalPattern_le_full :
    (internalPattern b).grp R ≤ (Pattern.full n).grp R :=
  fun _ h _ _ hij => h (fun h' => hij h'.1)

theorem radicalPattern_le_full (hb : Monotone b) :
    (Pattern.ofLT b).grp R ≤ (Pattern.full n).grp R :=
  fun _ h _ _ hij => h (fun h' => hij (lt_of_not_ge (fun hle=>h'.not_ge (hb hle))))

def internalInclusion : (internalPattern b).grp R →* (Pattern.full n).grp R :=
  Subgroup.inclusion (internalPattern_le_full b)

def radicalInclusion (hb : Monotone b) : (Pattern.ofLT b).grp R →* (Pattern.full n).grp R :=
  Subgroup.inclusion (radicalPattern_le_full b hb)

/-- Keeping the actual entries within diagonal blocks is the projection from
the full upper unipotent group to its upper unipotent Levi factor. -/
def internalPart (u : (Pattern.full n).grp R) : (internalPattern b).grp R :=
  grpOfCoords (internalPattern b) (fun ij => u.val ij.val.1 ij.val.2)

theorem internalPart_apply_same (u : (Pattern.full n).grp R) {i j : Fin n} (h : b i=b j) :
    (internalPart b u).val i j = u.val i j := by
  by_cases hij : i<j
  · exact grpOfCoords_apply_of_lt (internalPattern b) _ ⟨hij,h⟩
  · rw [(internalPart b u).property (fun h' => hij h'.1),u.property hij]

theorem internalPart_apply_diff (u : (Pattern.full n).grp R) {i j : Fin n} (h : b i≠b j) :
    (internalPart b u).val i j = (1 : Matrix (Fin n) (Fin n) R) i j :=
  (internalPart b u).property (fun h' => h h'.2)

theorem internalPart_mul (hb : Monotone b) (u v : (Pattern.full n).grp R) :
    internalPart b (u*v) = internalPart b u * internalPart b v := by
  apply Subtype.ext
  apply Units.ext
  apply (internalPart b (u*v)).property.ext_mat (internalPart b u * internalPart b v).property
  intro i j hij
  have hh : i<j∧b i=b j := hij
  rw [internalPart_apply_same b _ hh.2]
  change (u.val.val*v.val.val) i j = ((internalPart b u).val.val*(internalPart b v).val.val) i j
  rw [u.property.mul_apply_of_lt v.property hh.1,
    (internalPart b u).property.mul_apply_of_lt (internalPart b v).property hij]
  rw [internalPart_apply_same b _ hh.2,internalPart_apply_same b _ hh.2]
  congr 1
  have he : (Pattern.full n).between i j = (internalPattern b).between i j := by
    ext k
    simp only [Pattern.mem_between, Pattern.full_lt, internalPattern]
    constructor
    · rintro ⟨hik,hkj⟩
      have hbi : b i=b k := le_antisymm (hb hik.le) ((hb hkj.le).trans_eq hh.2.symm)
      exact ⟨⟨hik,hbi⟩,⟨hkj,hbi.symm.trans hh.2⟩⟩
    · rintro ⟨⟨hik,_⟩,⟨hkj,_⟩⟩
      exact ⟨hik,hkj⟩
  rw [he]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hik,hkj⟩ := ((internalPattern b).mem_between i j k).1 hk
  rw [internalPart_apply_same b _ hik.2,internalPart_apply_same b _ hkj.2]

def internalProjection (hb : Monotone b) : (Pattern.full n).grp R →* (internalPattern b).grp R where
  toFun := internalPart b
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    apply (internalPart b 1).property.ext_mat ((internalPattern b).grp R).one_mem
    intro i j hij
    exact internalPart_apply_same b 1 hij.2
  map_mul' := internalPart_mul b hb

theorem internalProjection_inclusion (hb : Monotone b) (w : (internalPattern b).grp R) :
    internalProjection b hb (internalInclusion b w) = w := by
  apply Subtype.ext
  apply Units.ext
  apply (internalPart b (internalInclusion b w)).property.ext_mat w.property
  intro i j hij
  exact internalPart_apply_same b _ hij.2

theorem internalProjection_eq_one_iff (hb : Monotone b) (u : (Pattern.full n).grp R) :
    internalProjection b hb u = 1 ↔ u.val ∈ (Pattern.ofLT b).grp R := by
  constructor
  · intro hu i j hij
    by_cases hl : i<j
    · have hsame : b i=b j := le_antisymm (hb hl.le) (le_of_not_gt hij)
      have hentry := internalPart_apply_same b u hsame
      change internalPart b u = 1 at hu
      rw [hu] at hentry
      exact hentry.symm
    · exact u.property hl
  · intro hu
    apply Subtype.ext
    apply Units.ext
    apply (internalPart b u).property.ext_mat ((internalPattern b).grp R).one_mem
    intro i j hij
    rw [internalPart_apply_same b u hij.2]
    exact hu (not_lt_of_ge hij.2.ge)

theorem internalProjection_radical (hb : Monotone b) (v : (Pattern.ofLT b).grp R) :
    internalProjection b hb (radicalInclusion b hb v) = 1 :=
  (internalProjection_eq_one_iff b hb _).2 v.property

/-- A genuine semidirect factorization into the parabolic radical followed by
the upper unitriangular Levi subgroup, in actual matrix multiplication. -/
def blockRadicalEquiv (hb : Monotone b) :
    (Pattern.ofLT b).grp R × (internalPattern b).grp R ≃ (Pattern.full n).grp R where
  toFun vw := radicalInclusion b hb vw.1 * internalInclusion b vw.2
  invFun u :=
    let w := internalProjection b hb u
    let v := u * (internalInclusion b w)⁻¹
    (⟨v.val,(internalProjection_eq_one_iff b hb v).1 (by
      dsimp [v]
      rw [map_mul,map_inv,internalProjection_inclusion,mul_inv_cancel])⟩,w)
  left_inv vw := by
    have hw : internalProjection b hb (radicalInclusion b hb vw.1 * internalInclusion b vw.2) = vw.2 := by
      rw [map_mul,internalProjection_radical,internalProjection_inclusion,one_mul]
    apply Prod.ext
    · apply Subtype.ext
      change (radicalInclusion b hb vw.1 * internalInclusion b vw.2 *
        (internalInclusion b (internalProjection b hb
          (radicalInclusion b hb vw.1 * internalInclusion b vw.2)))⁻¹).val = vw.1.val
      rw [hw,mul_assoc,mul_inv_cancel,mul_one]
      rfl
    · exact hw
  right_inv u := by
    change (u*(internalInclusion b (internalProjection b hb u))⁻¹) *
      internalInclusion b (internalProjection b hb u) = u
    group

end TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
end
end
