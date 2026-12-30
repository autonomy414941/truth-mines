module

public import TruthMines.Results.JacobianElliptic.LinearStep

/-!
# Following a simple root down to weight zero
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

/-- Changes made strictly below s preserve the whole initial polynomial at s and above. -/
structure Slide (s : ℤ) (g : LaurentPolyY K →+* LaurentPolyY K) : Prop where
  inj : Function.Injective g
  const : ∀ x, g (C x)=C x
  pair : ∀ {P Q}, Pair 2 3 P Q → Pair 2 3 (g P) (g Q)
  keep : ∀ {U : LaurentPolyY K} {w t : ℤ}, s≤t → Sharp 1 t w U →
    Sharp 1 t w (g U) ∧ face 1 t w (g U)=face 1 t w U

theorem Slide.more {g : LaurentPolyY K →+* LaurentPolyY K}
    (h : Slide (s-1) g) (z : K) : Slide s (g.comp (shearAut (-(s-1)) z)) := by
  refine ⟨h.inj.comp (shearAut_bijective _ _).1,
    fun c => by rw [RingHom.comp_apply,shearAut_C,h.const],
    fun hp => h.pair (hp.shear _ _),?_⟩
  intro U w t ht hu
  have hh : 1 * -(-(s-1))<t := by omega
  have he := hu.lim.shear_face hh.le z
  rw [ite_eq_right hh.ne,map_zero,add_zero,Polynomial.comp_X] at he
  obtain ⟨a,b⟩ := h.keep (by omega : s-1≤t)
    (show Sharp 1 t w (shearAut (-(s-1)) z U) from
      ⟨hu.lim.shear hh.le z,he.trans_ne hu.top⟩)
  exact ⟨a,b.trans he⟩

theorem finish_linear [IsAlgClosed K] {P : LaurentPolyY K} {s d : ℤ}
    (hp : Sharp 1 s d P) (hz : (face 1 s d P).natTrailingDegree=1)
    (hd : 0<d) :
    ∃ g : LaurentPolyY K →+* LaurentPolyY K, Slide s g ∧
      Sharp 1 (s-d) 0 (g P) ∧ (face 1 (s-d) 0 (g P)).natDegree=1 := by
  obtain ⟨hs,he⟩ := unit_step hp hz
  by_cases h : d=1
  · rw [h,sub_self] at hs he
    rw [h]
    exact ⟨RingHom.id _,⟨Function.injective_id,fun _ => rfl,fun h => h,
      fun _ h => ⟨h,rfl⟩⟩,hs,he⟩
  obtain ⟨z,hz'⟩ := IsAlgClosed.exists_root (face 1 (s-1) (d-1) P)
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  have hm := Polynomial.rootMultiplicity_pos'.mpr ⟨hs.top,hz'⟩
  have hu := mult_le hs.top z
  have hj : 1 * -(-(s-1))=s-1 := by omega
  have hl := hs.lim.shear_face hj.le z
  rw [ite_eq_left hj] at hl
  have ha : Sharp 1 (s-1) (d-1) (shearAut (-(s-1)) z P) :=
    ⟨hs.lim.shear hj.le z,by rw [hl,ne_eq,Polynomial.comp_X_add_C_eq_zero_iff];exact hs.top⟩
  obtain ⟨g,hg,hg'⟩ := finish_linear ha
    (by rw [hl,← Polynomial.rootMultiplicity_eq_natTrailingDegree];omega) (by omega)
  rw [show s-1-(d-1)=s-d by omega] at hg'
  exact ⟨_,hg.more z,hg'⟩
termination_by d.toNat
decreasing_by omega

end
end TruthMines.JacobianElliptic
