module

public import TruthMines.Results.JacobianDoubleGap.Terminal
public import TruthMines.Results.JacobianDoubleGap.Determinant

/-!
# Eliminating positive weights by two independent equations
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

/-- The two incoming estimates persist when subtracting any polynomial
of incoming weight at most 3L from E. -/
structure Control (m : ℕ) (r s u v d D L : ℤ)
    (P H S B E : LaurentPolyY K) : Prop extends Terminal m r s u v d D L where
  hp : Bound r s (m*d) P
  hh : Bound r s d H
  hh' : Bound u v D H
  fh : ∃ c, c ≠ 0 ∧ face r s d H = Polynomial.C c * Polynomial.X
  hb : Bound r s (m*d-d) B
  fb : m-1 ≤ (face r s (m*d-d) B).natDegree
  approx : Bound u v (m*D-D) (B*S-E)
  flux : Bound u v 0 (3*laurentBracket P S+laurentBracket E H)

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}

theorem Control.change (h : Control m r s u v d D L P H S B E)
    (he : E=G+F) (hg : Bound u v (3*L) G) : Control m r s u v d D L P H S B F := by
  refine { h with approx := ?_,flux := ?_ }
  · rw [show B*S-F=B*S-E+G by rw [he];ring]
    exact h.approx.add (hg.weaken (by have := h.room;have := h.pos;omega))
  rw [show 3*laurentBracket P S+laurentBracket F H =
    3*laurentBracket P S+laurentBracket E H-laurentBracket G H by
      rw [he,laurentBracket_add_left];ring]
  exact h.flux.sub ((hg.bracket h.hh').weaken (by have := h.incoming;omega))

/-- Compare the highest transverse terms. The error E may be large
at the terminal weight, but its face there is too short. -/
theorem Control.less (h : Control m r s u v d D L P H S B E)
    (ha : m*d-d ≤ a) (he : Bound r s a E)
    (hc : m*d-d < a → Cap r s a (m-2) E) :
    Bound r s (max 0 (a-(m*d-d)-1)) S := by
  intro p hp
  by_contra! hh
  let n := vWeight r s S
  let t := m*d-d
  have ht : 0 < n ∧ a ≤ t+n := by
    have := weight_le_vWeight hp (ρ:=r) (σ:=s)
    dsimp [n,t]
    omega
  have hs : Bound r s n S := exact_limit _ _ _
  have ns : face r s n S ≠ 0 := exact_face h.hr.ne' _ (by intro e;simp [e] at hp)
  have nb : face r s t B ≠ 0 := by
    intro e
    have h₁ : m-1 ≤ (face r s t B).natDegree := h.fb
    rw [e,Polynomial.natDegree_zero] at h₁
    have := h.hm
    omega
  let j := (face r s (t+n) (B*S)).natDegree
  have hj : m-1≤j := by
    dsimp only [j,t]
    rw [h.hb.face_mul hs,Polynomial.natDegree_mul nb ns]
    exact h.fb.trans (Nat.le_add_right _ _)
  have nf : face r s (t+n) (B*S) ≠ 0 := by
    rw [h.hb.face_mul hs]
    exact mul_ne_zero nb ns
  obtain ⟨i,hij,hw⟩ := top_point nf
  change (i,j) ∈ (B*S).coeff.support at hij
  change r*i+s*j=t+n at hw
  have ho := weights r s u v (i,j)
  change r*(u*i+v*j)-u*(r*i+s*j)=(r*v-u*s)*j at ho
  rw [hw] at ho
  have hu := h.outside (by unfold t;omega : m*d-d<t+n) (by have := h.hm;omega : m-1≤(j:ℤ)) ho
  have hv := coeff_absent h.approx hu
  rw [coeff_sub,sub_eq_zero] at hv
  have hp' : (i,j) ∈ E.coeff.support := Finsupp.mem_support_iff.mpr
    (hv ▸ Finsupp.mem_support_iff.mp hij)
  have hl : r*i+s*j≤a := he _ hp'
  have hn := hc (by unfold t at hw;omega) _ hp' (by change r*i+s*j=a;omega)
  simp only at hn
  have := h.hm
  omega

end
end TruthMines.JacobianDoubleGap
