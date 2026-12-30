module

public import TruthMines.Results.JacobianDegreeColumn.Ramification
public import TruthMines.Results.JacobianDegreeColumn.Weights
public import TruthMines.Results.JacobianDegreeColumn.Roots


/-!
# Following a root to the lower end of its translated face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {r s d : ℤ} {m n : ℕ} {P Q : LaurentPolyY K} {B : Polynomial K}
variable {I : ℤ} {j k b : ℕ}

private theorem bottom_of_low {A : ℤ} {N : ℕ} (hr : 0 < r)
    (bp : Bound r s d P) (fp : face r s d P ≠ 0) (hw : r*A+s*N = d)
    (hl : (face r s d P).natTrailingDegree = N) : Bottom r s A N P := by
  have ht : (face r s d P).coeff N ≠ 0 := by
    rw [← hl]
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr fp
  rw [coeff_face hr.ne' hw] at ht
  refine ⟨ht, hw.symm ▸ bp, ?_⟩
  intro p hp hh
  have hn : (face r s d P).coeff p.2 ≠ 0 := by
    rw [coeff_face hr.ne' (show r*p.1+s*p.2 = d from hh.trans hw)]
    exact Finsupp.mem_support_iff.mp hp
  rw [← hl]
  exact Polynomial.natTrailingDegree_le_of_ne_zero hn

theorem Chart.at_zero (h : Chart r s d m n P Q B)
    (hw : r*I+s*k = d) (hk : B.rootMultiplicity 0 = k) :
    Vertex r s I k m n P Q := by
  refine ⟨h.pair,h.hr,?_,?_⟩
  · apply bottom_of_low h.hr h.bp (h.fp.ne h.hb) (by rw [scaled, hw])
    rw [h.fp.low h.hb,hk]
  apply bottom_of_low h.hr h.bq (h.fq.ne h.hb) (by rw [scaled, hw])
  rw [h.fq.low h.hb,hk]

private theorem shear_bottom {z : K} (bp : Bound 1 s (m*d) P) (hp : Power 1 s d m P B)
    (hb : B ≠ 0) (hw : 1*I+s*k = d) (hk : B.rootMultiplicity z = k) :
    Bottom 1 s (m*I) (m*k) (shearAut (-s) z P) := by
  have hs : 1 * -(-s) = s := by simp
  have hf := bp.shear_face hs.le z
  rw [ite_eq_left hs] at hf
  apply bottom_of_low (by decide : (0 : ℤ) < 1) (bp.shear hs.le z) _ (by rw [scaled,hw])
  · rw [hf, ← Polynomial.rootMultiplicity_eq_natTrailingDegree,hp.mult hb,hk]
  rw [hf,ne_eq,Polynomial.comp_X_add_C_eq_zero_iff]
  exact hp.ne hb

theorem Chart.translate {z : K} (h : Chart 1 s d m n P Q B)
    (hw : 1*I+s*k = d) (hk : B.rootMultiplicity z = k) :
    Vertex 1 s I k m n (shearAut (-s) z P) (shearAut (-s) z Q) :=
  ⟨h.pair.shear _ _,h.hr,shear_bottom h.bp h.fp h.hb hw hk,
    shear_bottom h.bq h.fq h.hb hw hk⟩

/-- A ramification followed by a shear, for a nonzero root at a rational slope. -/
theorem Chart.follow [CharZero K] {z : K} (h : Chart r s d m n P Q B)
    (hw : 1*I+(r+s-1)*k = d) (hk : B.rootMultiplicity z = k) :
    ∃ U V : LaurentPolyY K, Vertex 1 (r+s-1) I k m n U V := by
  have fp : Power 1 (r+s-1) d m (ramify r P) B := by
    unfold Power
    rw [ramify_face h.bp]
    exact h.fp
  have fq : Power 1 (r+s-1) d n (ramify r Q) B := by
    unfold Power
    rw [ramify_face h.bq]
    exact h.fq
  exact ⟨_,_,(h.pair.ramify h.hr).shear _ z,by decide,
    shear_bottom (ramify_bound h.bp) fp h.hb hw hk,
    shear_bottom (ramify_bound h.bq) fq h.hb hw hk⟩

theorem corner_bottom {A : ℤ} {N : ℕ} (h : Corner r s A N P) : Bottom r s A N P := by
  refine ⟨h.tip,h.bound,?_⟩
  intro p hp he
  by_cases eq : p = (A,N)
  · rw [eq]
  exact ((h.strict _ hp eq).ne he).elim

/-- A root of full multiplicity clears both edges in the integral chart. -/
theorem Chart.clear {z : K} (h : Chart 1 s (1*I+s*b) m n P Q B)
    (hb : B.natDegree = b) (hk : B.rootMultiplicity z = b) :
    ∃ t : K, Vertex 1 s I b m n (shearAut (-s) t P) (shearAut (-s) t Q) ∧
      Corner 1 s (m*I) (m*b) (shearAut (-s) t P) := by
  obtain ⟨a,ha,hh⟩ := max_power h.hb (hk.trans hb.symm)
  rw [hb] at hh
  obtain ⟨c,hc,fp⟩ := h.fp
  obtain ⟨u,hu,fq⟩ := h.fq
  have hs : Single 1 s (1*I+s*b) b m n P Q := by
    refine ⟨z,c*a^m,u*a^n,mul_ne_zero hc (pow_ne_zero _ ha),
      mul_ne_zero hu (pow_ne_zero _ ha),?_,?_⟩
    · rw [fp,hh,mul_pow,← pow_mul,mul_comm b m,map_mul,map_pow,mul_assoc]
    rw [fq,hh,mul_pow,← pow_mul,mul_comm b n,map_mul,map_pow,mul_assoc]
  obtain ⟨t,p,q⟩ := hs.cut h.hr.ne' (show 1 * -(-s) = s by simp) h.bp h.bq
  exact ⟨t,⟨h.pair.shear _ t,h.hr,corner_bottom p,corner_bottom q⟩,p⟩

end
end TruthMines.JacobianDegreeColumn
