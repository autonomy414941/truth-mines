module

public import TruthMines.Results.JacobianElliptic.Scaling

/-!
# Minimality of the equation over the finite base line
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}
variable {A B U V : Polynomial K} {c : K}

open Polynomial

/-- A minimal short equation at the finite linear primes. -/
def MinimalPair (A B : Polynomial K) : Prop :=
  ∀ c : K, (X-C c)^4 ∣ A → (X-C c)^6 ∣ B → False

private theorem descent (L : Lens P Q)
    (h : Presents P (baseAt P A) (baseAt P B))
    (ha : A=(X-C c)^4*U) (hb : B=(X-C c)^6*V) :
    Presents P (baseAt P U) (baseAt P V) ∧
      U.natDegree+V.natDegree<A.natDegree+B.natDegree := by
  have hn := baseAt_ne L (X_sub_C_ne_zero c)
  have hs := h.rescale ((ground P).inv_mem (baseAt_mem P (X-C c))) (inv_ne_zero hn)
  rw [ha,hb,map_mul,map_mul,map_pow,map_pow,← mul_assoc,← mul_assoc,
    ← mul_pow,inv_mul_cancel₀ hn,one_pow,one_mul,← mul_pow,inv_mul_cancel₀ hn,
    one_pow,one_mul] at hs
  refine ⟨hs,?_⟩
  have atLeastOne : U≠0 ∨ V≠0 := by
    by_contra! e
    apply hs.1
    rw [e.1,e.2,map_zero]
    ring
  have d (i : ℕ) (F : Polynomial K) (hF : F≠0) :
      ((X-C c)^i*F).natDegree=i+F.natDegree := by
    rw [natDegree_mul (pow_ne_zero i (X_sub_C_ne_zero _)) hF,natDegree_pow,
      natDegree_X_sub_C,mul_one]
  rw [ha,hb]
  by_cases hu : U=0
  · rw [hu,d _ _ (atLeastOne.resolve_left (not_not.mpr hu)),mul_zero]
    omega
  rw [d _ _ hu]
  by_cases hv : V=0
  · rw [hv,mul_zero];omega
  rw [d _ _ hv]
  omega

theorem minimize {A B : Polynomial K} (L : Lens P Q) (h : Presents P (baseAt P A) (baseAt P B)) :
    ∃ U V, Presents P (baseAt P U) (baseAt P V) ∧ MinimalPair U V := by
  by_cases hm : MinimalPair A B
  · exact ⟨A,B,h,hm⟩
  unfold MinimalPair at hm
  push Not at hm
  obtain ⟨c,⟨U,hu⟩,⟨V,hv⟩,_⟩ := hm
  obtain ⟨he,hd⟩ := descent L h hu hv
  exact minimize L he
termination_by A.natDegree+B.natDegree

theorem minimal_model [CharZero K] [IsAlgClosed K] (h : IsPlanarKellerPair P Q)
    (ha : a∈ground P) (hb : b∈ground P) (he : Presents P a b) :
    ∃ A B x y t, Model P (baseAt P A) (baseAt P B) x y t ∧ MinimalPair A B := by
  obtain ⟨L⟩ := has_lens h
  obtain ⟨A,B,hp⟩ := he.polynomial ha hb L
  obtain ⟨U,V,⟨hd,u,v,hc,hg⟩,hm⟩ := minimize L hp
  have hu := baseAt_mem P U
  have hv := baseAt_mem P V
  exact ⟨U,V,u,v,_,⟨flow (diff_base hu) (diff_base hv) hd hc (hg.moving h),
    hu,hv,hd,hg⟩,hm⟩

end
end TruthMines.JacobianElliptic
