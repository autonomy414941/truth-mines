module

public import TruthMines.Results.JacobianElliptic.Refine
public import TruthMines.Results.JacobianElliptic.Chart
public import TruthMines.Results.JacobianIntermediate.Place

/-!
# Secondary orders at points of the projective line of a chart
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H Z T : MvPolynomial (Fin 2) K}
variable {r s d j w i l u v : ℤ} {z c : K} {A B : Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K}

theorem Refines.adjust {R : Type*} [CommRing R] [IsDomain R]
    {W : WeightFn R} {S : R → ℤ} (p : Refines W S)
    (hd : 0<d) (j : ℤ) : Refines W (fun a => d*S a-j*W.val a) := by
  constructor
  · intro x y hx hy
    rw [p.mul hx hy,W.mul hx hy]
    ring
  intro x y hx hy h
  obtain ⟨hn,hw,hs⟩ := p.add hx hy (by
    rcases h with h|⟨h,h'⟩
    · exact .inl h
    right
    rw [h] at h'
    exact ⟨h,lt_of_mul_lt_mul_left (by omega : d*S y<d*S x) hd.le⟩)
  exact ⟨hn,hw,by rw [hs,hw]⟩

namespace Chart
variable (D : Chart K) (B : Place K)

private theorem add_wins (hf : F≠0) (hg : G≠0)
    (h : D.wt G<D.wt F ∨ D.wt G=D.wt F ∧ B.val (D.init G)<B.val (D.init F)) :
    face D.r D.s (D.wt F) (D.f (F+G))≠0 ∧
      B.val (face D.r D.s (D.wt F) (D.f (F+G)))=B.val (D.init F) := by
  rw [map_add,face_add]
  rcases h with h|⟨e,h⟩
  · rw [(D.sharp hg).lim.face_zero h,add_zero]
    exact ⟨D.init_ne hf,rfl⟩
  have h' := B.sub_eq (D.init_ne hf) (neg_ne_zero.mpr (D.init_ne hg))
    (by rw [B.neg (D.init_ne hg)];exact h)
  rw [sub_neg_eq_add] at h'
  have he : face D.r D.s (D.wt F) (D.f G)=D.init G := by rw [init, e]
  rw [he]
  exact h'

theorem refines : Refines D.weight (fun F => B.val (D.init F)) := by
  constructor
  · intro F G hf hg
    rw [D.init_mul hf hg,B.mul (D.init_ne hf) (D.init_ne hg)]
  intro F G hf hg h
  change D.wt G<D.wt F ∨ D.wt G=D.wt F ∧ _ at h
  obtain ⟨hn,he⟩ := D.add_wins B hf hg h
  have hs : Sharp D.r D.s (D.wt F) (D.f (F+G)) := by
    refine ⟨?_,hn⟩
    rw [map_add]
    exact (D.sharp hf).lim.add ((D.sharp hg).lim.weaken (h.elim (·.le) (·.1.le)))
  exact ⟨fun e => hs.ne (by rw [e,map_zero]),D.wt_eq hs,by rw [D.init_eq hs];exact he⟩

def secondary (x : Plane K) := (D.refines B).extend x

theorem secondary_inc (hf : F≠0) : D.secondary B (inc F)=B.val (D.init F) :=
  (D.refines B).on_inc hf

theorem secondary_refines : Refines D.W (D.secondary B) := (D.refines B).field

end Chart

end
end TruthMines.JacobianElliptic
