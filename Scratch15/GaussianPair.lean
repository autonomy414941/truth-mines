module

public import Scratch15.ConeSelmer

/-! Orthogonal decomposition for the conjugate-pair locus in a cubic pencil.
The involution and CM automorphism are data. The height form in the last
two results is the number field pairing in Core. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace Projection.GaussianPair

structure CM (B : Type*) [AddCommGroup B] where
  c : B →+ B
  j : B →+ B
  cc : ∀ x, c (c x) = x
  jj : ∀ x, j (j x) = -x
  cj : ∀ x, c (j x) = -j (c x)

namespace CM
variable {B : Type*} [AddCommGroup B] (g : CM B)

def fixed : AddSubgroup B where
  carrier := {x | g.c x = x}
  zero_mem' := map_zero _
  add_mem' {x y} (hx : g.c x = x) (hy : g.c y = y) := show g.c (x+y) = x+y by
    rw [map_add,hx,hy]
  neg_mem' {x} (hx : g.c x = x) := show g.c (-x) = -x by rw [map_neg,hx]

def tr : B →+ B := AddMonoidHom.id _ + g.c

theorem trace (P : B) : g.tr P = P + g.c P := rfl

def assemble : g.fixed × g.fixed →+ B where
  toFun z := z.1.val + g.j z.2.val
  map_zero' := by simp
  map_add' u v := by simp; abel

theorem trace_assemble (X Y : g.fixed) :
    g.tr (g.assemble (X,Y)) = X.val + X.val := by
  have hx : g.c X.val = X.val := X.prop
  have hy : g.c Y.val = Y.val := Y.prop
  change g.tr (X.val + g.j Y.val) = _
  rw [trace,map_add,hx,g.cj,hy]
  abel

def twice : g.fixed →+ B := g.fixed.subtype + g.fixed.subtype

theorem by_trace : g.assemble.range = g.twice.range.comap g.tr := by
  ext P
  constructor
  · rintro ⟨⟨X,Y⟩,rfl⟩
    exact ⟨X,(g.trace_assemble X Y).symm⟩
  · rintro ⟨X,(h : X.val + X.val = P + g.c P)⟩
    have hx : g.c X.val = X.val := X.prop
    have hm : g.c (X.val-P) = -(X.val-P) := by rw [map_sub,hx]; abel_nf; grind
    let Y : g.fixed := ⟨g.j (X.val-P), show g.c (g.j (X.val-P)) = g.j (X.val-P) by
      rw [g.cj,hm,map_neg,neg_neg]⟩
    refine ⟨(X,Y),?_⟩
    change X.val + g.j (g.j (X.val-P)) = P
    rw [g.jj]; abel

theorem norm_index : g.assemble.range.index = g.twice.range.relIndex g.tr.range := by
  rw [by_trace,AddSubgroup.index_comap]

def kernelEquiv : g.assemble.ker ≃ g.twice.ker where
  toFun P := ⟨P.val.1, by
    rw [AddMonoidHom.mem_ker]
    have h := g.trace_assemble P.val.1 P.val.2
    rw [show (P.val.1,P.val.2) = P.val from rfl,
        show g.assemble P.val = 0 from P.prop,map_zero] at h
    exact h.symm⟩
  invFun X :=
    let Y : g.fixed := ⟨g.j X.val.val, by
      have h : g.c X.val.val = X.val.val := X.val.prop
      have h2 : X.val.val + X.val.val = 0 := X.prop
      change g.c (g.j X.val.val) = _
      rw [g.cj,h,← map_neg,neg_eq_of_add_eq_zero_left h2]⟩
    ⟨(X.val,Y), show X.val.val + g.j (g.j X.val.val) = 0 by rw [g.jj,add_neg_cancel]⟩
  left_inv P := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    apply Subtype.ext
    have h : P.val.1.val + g.j P.val.2.val = 0 := P.prop
    change g.j P.val.1.val = P.val.2.val
    rw [eq_neg_of_add_eq_zero_left h, map_neg,g.jj,neg_neg]
  right_inv X := rfl

theorem ker_card : Nat.card g.assemble.ker = Nat.card g.twice.ker :=
  Nat.card_congr g.kernelEquiv
end CM

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
  (W : WeierstrassCurve K) [W.IsElliptic] (g : CM W.toAffine.Point)
local notation "pair" => numberFieldNeronTatePairing W

theorem orthogonal (hc : ∀ P Q, pair (g.c P) (g.c Q) = pair P Q) (X Y : g.fixed) :
    pair X.val (g.j Y.val) = 0 := by
  have h := hc X.val (g.j Y.val)
  rw [show g.c X.val = X.val from X.prop, g.cj, show g.c Y.val = Y.val from Y.prop,
    numberFieldNeronTatePairing_comm W X.val (-_), numberFieldNeronTatePairing_neg_left,
    numberFieldNeronTatePairing_comm W (g.j Y.val)] at h
  linarith

theorem diagonal (hc : ∀ P Q, pair (g.c P) (g.c Q) = pair P Q)
    (hj : ∀ P, pair (g.j P) (g.j P) = pair P P) (X Y : g.fixed) :
    let P := g.assemble (X,Y)
    2 * pair P P + pair (g.tr P) (g.tr P) = 6 * pair X.val X.val + 2 * pair Y.val Y.val := by
  dsimp only
  rw [g.trace_assemble]
  change 2 * pair (X.val+g.j Y.val) (X.val+g.j Y.val) + _ = _
  rw [numberFieldNeronTatePairing_add_left,numberFieldNeronTatePairing_comm W X.val (_+_),
    numberFieldNeronTatePairing_add_left,numberFieldNeronTatePairing_comm W (g.j Y.val) X.val,
    numberFieldNeronTatePairing_comm W (g.j Y.val) (_+_),numberFieldNeronTatePairing_add_left,
    orthogonal W g hc,hj,numberFieldNeronTatePairing_add_left,
    numberFieldNeronTatePairing_comm W X.val (X.val+X.val),
    numberFieldNeronTatePairing_add_left]
  ring

end Projection.GaussianPair
