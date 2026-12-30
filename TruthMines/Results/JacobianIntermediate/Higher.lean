module

public import TruthMines.Results.JacobianIntermediate.TopRatio

/-!
# Monotonicity of transverse degree along the interval of weights
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

theorem wt_sharp (hp : Sharp r s d P) : vWeight r s P=d :=
  le_antisymm (vWeight_le_of_bound hp.ne hp.lim)
    (le_of_not_gt fun h => hp.top ((exact_limit _ _ _).face_zero h))

theorem degree_monotone (hr : 0<r) (hu : 0<u) (hs : u*s≤r*v)
    (hp : Sharp r s d P) (hq : Sharp u v e P) :
    (face r s d P).natDegree ≤ (face u v e P).natDegree := by
  obtain ⟨i,hi,he⟩ := top_point hp.top
  obtain ⟨j,hj,hf⟩ := top_point hq.top
  let p := (i,(face r s d P).natDegree)
  let q := (j,(face u v e P).natDegree)
  have hx : weight r s q ≤ weight r s p := (hp.lim q hj).trans_eq he.symm
  have hy : weight u v p ≤ weight u v q := (hq.lim p hi).trans_eq hf.symm
  rcases hs.eq_or_lt with hm|hm
  · have he' : weight u v p=e := by
      apply mul_left_cancel₀ hr.ne'
      change weight u v q=e at hf
      linarith only [weights r s u v p,weights r s u v q,congrArg (r*·) hf,
        mul_le_mul_of_nonneg_left hx hu.le,mul_le_mul_of_nonneg_left hy hr.le,
        congrArg (·*(p.2:ℤ)) hm,congrArg (·*(q.2:ℤ)) hm]
    exact Polynomial.le_natDegree_of_ne_zero (face_spot hu hi he')
  change p.2 ≤ q.2
  apply Int.ofNat_le.mp
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hm)
  linarith only [weights r s u v p,weights r s u v q,mul_le_mul_of_nonneg_left hx hu.le,
    mul_le_mul_of_nonneg_left hy hr.le]

theorem higher_pos (hr : 0<r) (hu : 0<u) (hs : u*s≤r*v)
    (hp : Sharp r s d P) (hd : 0<d) : 0<vWeight u v P := by
  obtain ⟨p,h,h'⟩ := exists_mem_support_weight_eq_vWeight r s hp.ne
  rw [wt_sharp hp] at h'
  apply lt_of_lt_of_le _ (weight_le_vWeight h)
  apply pos_of_mul_pos_right _ hr.le
  linarith only [weights r s u v p,congrArg (u*·) h',
    mul_nonneg (sub_nonneg.mpr hs) (Int.natCast_nonneg p.2),mul_pos hu hd]

theorem above_zero (hr : 0<r) (hu : 0<u) (hs : u*s<r*v)
    (hp : Sharp r s 0 P) (hn : 0<(face r s 0 P).natDegree)
    (hf : Sharp u v e P) :
    0<e ∧ 0<(face u v e P).natDegree ∧ (face u v e P).IsRoot 0 := by
  obtain ⟨i,hi,he⟩ := top_point hp.top
  let p := (i,(face r s 0 P).natDegree)
  have hw : 0<e := by
    apply lt_of_lt_of_le _ (hf.lim p hi)
    apply pos_of_mul_pos_right _ hr.le
    change weight r s p=0 at he
    linarith only [weights r s u v p,congrArg (u*·) he,
      mul_pos (sub_pos.mpr hs) (show 0<(p.2:ℤ) by exact_mod_cast hn)]
  refine ⟨hw,hn.trans_le (degree_monotone hr hu hs.le hp hf),?_⟩
  rw [Polynomial.IsRoot.def,← Polynomial.coeff_zero_eq_eval_zero]
  by_contra hh
  obtain ⟨j,hj,hj'⟩ := point_of_face_coeff hh
  have hx : r*j+s*↑(0:ℕ)≤0 := hp.lim _ hj
  have hy : u*j+v*↑(0:ℕ)=e := hj'
  simp only [Nat.cast_zero,mul_zero,add_zero] at hx hy
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hu.le
    (nonpos_of_mul_nonpos_right hx hr))) (hy ▸ hw)

end
end TruthMines.JacobianIntermediate
