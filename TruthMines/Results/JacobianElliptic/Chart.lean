module

public import TruthMines.Results.JacobianElliptic.Chain

/-!
# Polynomial and field weights in a Laurent chart
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H Z T : MvPolynomial (Fin 2) K}
variable {r s d j w i l u v : ℤ} {z c : K} {A B : Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K}

/-- A fixed Laurent chart with positive first weight. -/
structure Chart (K : Type*) [Field K] where
  f : MvPolynomial (Fin 2) K →+* LaurentPolyY K
  inj : Function.Injective f
  constants : ∀ c, f (MvPolynomial.C c)=C c
  r : ℤ
  s : ℤ
  pos : 0<r
  bracket : Preserves f

namespace Chart
variable (L : Chart K)

def wt (F : MvPolynomial (Fin 2) K) := vWeight L.r L.s (L.f F)
def init (F : MvPolynomial (Fin 2) K) := face L.r L.s (L.wt F) (L.f F)

theorem sharp (hf : F≠0) : Sharp L.r L.s (L.wt F) (L.f F) :=
  sharp_exact L.pos.ne' L.s ((map_ne_zero_iff L.f L.inj).mpr hf)

theorem init_ne (hf : F≠0) : L.init F≠0 := (L.sharp hf).top

theorem wt_eq (h : Sharp L.r L.s w (L.f F)) : L.wt F=w := wt_sharp h

theorem init_eq (h : Sharp L.r L.s w (L.f F)) :
    L.init F=face L.r L.s w (L.f F) := by rw [init,L.wt_eq h]

theorem wt_mul (hf : F≠0) (hg : G≠0) : L.wt (F*G)=L.wt F+L.wt G :=
  L.wt_eq (by rw [map_mul];exact (L.sharp hf).mul (L.sharp hg))

theorem init_mul (hf : F≠0) (hg : G≠0) : L.init (F*G)=L.init F*L.init G := by
  rw [init,L.wt_mul hf hg,map_mul,(L.sharp hf).lim.face_mul (L.sharp hg).lim]
  rfl

theorem init_dvd (h : F ∣ G) (hg : G≠0) : L.init F ∣ L.init G := by
  obtain ⟨H,rfl⟩ := h
  rw [L.init_mul (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  exact dvd_mul_right _ _

def weight : WeightFn (MvPolynomial (Fin 2) K) where
  val := L.wt
  mul := L.wt_mul
  add := by
    intro F G hf hg hh
    apply vWeight_le_of_bound (L.sharp hh).ne
    rw [map_add]
    exact ((L.sharp hf).lim.weaken (le_max_left _ _)).add
      ((L.sharp hg).lim.weaken (le_max_right _ _))

def W := liftWeight L.weight

theorem inc_wt (hf : F≠0) : L.W.val (inc F)=L.wt F := lift_inc _ hf

theorem scalar (hc : c≠0) : Sharp L.r L.s 0 (L.f (MvPolynomial.C c)) := by
  rw [L.constants]
  exact ⟨bound_C _ _ _,by rw [face_C];exact Polynomial.C_ne_zero.mpr hc⟩

theorem estimate (hp : P≠0) : Estimate P L.W (L.wt P-(L.r+L.s)) := by
  apply Estimate.lift L.weight (fun _ hn => L.wt_eq (L.scalar hn))
  intro F hf hn
  obtain ⟨c,hc,he⟩ := L.bracket
  have hs : Sharp L.r L.s 0 (C c) :=
    ⟨bound_C _ _ _,by rw [face_C];exact Polynomial.C_ne_zero.mpr hc⟩
  have h := (L.sharp hp).lim.bracket (L.sharp hf).lim
  rw [he] at h
  change L.wt (jacobianBracket P F)≤L.wt F+_
  by_contra! e
  exact (hs.mul (L.sharp hn)).top (h.face_zero (by omega))

end Chart

end
end TruthMines.JacobianElliptic
