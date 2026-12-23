module

public import TruthMines.HodgeChernLifting.Cone
public import TruthMines.HodgeChernLifting.Initial
public import TruthMines.HodgeChernLifting.Kuranishi
public import TruthMines.HodgeChernLifting.Finite

/-!
# Horizontal propagation from the closed-fibre product

We construct a solution over a module-finite integral extension of
the entire deformation base, realized as a quotient of the slice. The two central tests concern only
the mixed trace powers on the closed fibre and the quadratic
obstruction map there. The hypothesis on the whole deformation is
the Chern period condition on the original pencil.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing
open scoped TensorProduct

variable {A R ι δ κ : Type*} [CommRing A] [IsLocalRing A] [Ring R] [Algebra A R] [Fintype ι]

private theorem vanishes_in_fibre {K : Type*} [Field K] [Algebra A K]
    (hz : ∀ a ∈ maximalIdeal A, algebraMap A K a = 0)
    (y : K) {x : R} (hx : x ∈ thick R (maximalIdeal A)) : y ⊗ₜ[A] x = 0 := by
  refine Submodule.smul_induction_on hx (fun a ha v _ => ?_) (fun v w hv hw => ?_)
  · rw [← TensorProduct.smul_tmul, Algebra.smul_def, hz a ha, zero_mul, TensorProduct.zero_tmul]
  · rw [TensorProduct.tmul_add, hv, hw, add_zero]

/-- The test is independent of all positive-order corrections to the
representatives and to the mixed curvature. -/
theorem SeparatesCone.congr {τ : κ → R →ₗ[A] A} {q q' : ι → R}
    {b b' : R} {p : δ → ι → A} (h : SeparatesCone τ q b p)
    (hq : ∀ i, q' i - q i ∈ thick R (maximalIdeal A))
    (hb : b' - b ∈ thick R (maximalIdeal A)) : SeparatesCone τ q' b' p := by
  intro K _ _ hz y hp hm
  have he (z : K) {v w : R} (hw : v - w ∈ thick R (maximalIdeal A)) :
      z ⊗ₜ[A] v = z ⊗ₜ[A] w := by
    rw [← sub_eq_zero, ← TensorProduct.tmul_sub]
    exact vanishes_in_fibre hz z hw
  have heq : combination (A := A) q' y = combination (A := A) q y :=
    Finset.sum_congr rfl fun i _ => he _ (hq i)
  rw [heq, he 1 hb] at hm
  exact h K hz y hp hm

variable (B : Type*) [CommRing B] [IsDomain B] [IsLocalRing B] [IsNoetherianRing B]
variable [IsPrecomplete (maximalIdeal B) B] [Algebra B A] [IsLocalHom (algebraMap B A)]
variable [Module.Finite B (A ⧸ maximalIdeal A)]
variable [Fintype δ] [IsNoetherianRing A] [HasUniqueDiv A]
variable [IsAdicComplete (maximalIdeal A) R]

/-- **Nonlinear Chern–Kuranishi propagation.** In the local parameter
ring A over the deformation base B, let v be a slice in the
degree-one cycles of the central complex. Assume the reference pencil
has Hodge periods. A projection separating the nonlinear obstruction
cone uses at most dim A − dim B rows. If the quadratic
obstruction on the chosen slice passes the degree test, there is a
degree-one correction, reducing to zero at the closed point, for
which the curvature vanishes on an integral branch finite and dominant
over the entire base.

The conclusion does not assume a smooth or flat moduli space. The
construction permits a ramified branch. -/
theorem chernKuranishiPropagation (C : Contraction A R ι)
    {s : R →+* R} {d e : R →ₗ[A] R} {f b c : R}
    (hcurv : IsCurved (Polynomial.mapRingHom s)
      (pencil d.toAddMonoidHom e.toAddMonoidHom) (total f b c))
    (hodd : ∀ x ∈ C.one, s x = -x) (hf : f ∈ C.two)
    (hd : ∀ x ∈ C.one, d x ∈ C.two)
    (τ : κ → R →ₗ[A] A)
    (htr : ∀ l, IsTrace s d.toAddMonoidHom (τ l).toAddMonoidHom)
    (he : ∀ l z, τ l (e z) = 0)
    (hper : ∀ l j, Polynomial.X ^ j ∣ onCoeffs (τ l).toAddMonoidHom (total f b c ^ j))
    (hft : f ∈ thick R ((maximalIdeal B).map (algebraMap B A)))
    (hδ : ∀ x, (d-C.D) x ∈ thick R ((maximalIdeal B).map (algebraMap B A)))
    (v : R) (hv : v ∈ C.one) (hm : v ∈ thick R (maximalIdeal A)) (hcycle : C.D v = 0)
    (p : δ → ι → A) (hsep : SeparatesCone τ C.Q b p)
    (hdim : (Fintype.card δ : ℕ∞) + (maximalIdeal B).height ≤ (maximalIdeal A).height)
    (N : ℕ) (hquad : CoversDegree ((maximalIdeal B).map (algebraMap B A)) (fun i => C.π i (v*v)) N) :
    ∃ x ∈ C.one, x ∈ thick R (maximalIdeal A) ∧
      x - v ∈ thick R ((maximalIdeal B).map (algebraMap B A) ⊔ maximalIdeal A ^ 2) ∧
      ∃ P : Ideal A, P.IsPrime ∧ P.comap (algebraMap B A) = ⊥ ∧ Module.Finite B (A ⧸ P) ∧
        (1 : A ⧸ P) ⊗ₜ[A] (f + d x + x*x) = 0 := by
  have ht := map_maximalIdeal_le (algebraMap B A)
  obtain ⟨x, hx, hxm, hxe, hxv⟩ := C.solve ht hft hδ hv hm
  have hw : C.remainder d f x ∈ C.two :=
    C.two.add_mem (C.two.add_mem hf (C.two.sub_mem (hd x hx) (C.differential x hx)))
      (C.one_mul x hx x hx)
  have hb : d (f + d x + x*x) = (f + d x + x*x)*x - x*(f + d x + x*x) := by
    have h := hcurv.twist_bianchi
      (a := Polynomial.C x) (by simp [Polynomial.coe_mapRingHom, hodd _ hx])
    rw [total_twist] at h
    have h' := congrArg Polynomial.constantCoeff h
    simp only [constant_pencil, constant_total, map_sub, map_mul, origin_C, twist] at h'
    exact h'
  obtain ⟨q, hq, herr⟩ := C.factor ht hδ hx hxm hcycle hxe hw hb
  let a : ι → A := fun i => C.π i (C.remainder d f x)
  have ha (i : ι) : a i ∈ maximalIdeal A :=
    thick_coeff (C.π i) (thick_mono
      (sup_le ht
        (Ideal.pow_le_self (by decide))) (C.quadratic_bound hft hδ hxm))
  have hs := hsep.congr (b' := b + e x) hq
    (by rw [add_sub_cancel_left]; exact thick_map e hxm)
  have hi := isolated_of_covers ht ha (C.initial_equations hft hδ hxm hm hxv) hquad
  obtain ⟨P, hP, htP, haP, h⟩ :=
    horizontalChernCriterion (algebraMap B A) hcurv τ htr he hper (hodd x hx) a q p herr ha hs hi hdim
  refine ⟨x, hx, hxm, hxv, P, hP, htP, finite_branch ?_, h⟩
  have hmP := le_maximalIdeal hP.ne_top
  refine le_antisymm ((Ideal.radical_mono (sup_le hmP ht)).trans_eq
    (inferInstance : (maximalIdeal A).IsPrime).radical) ?_
  exact hi.symm.le.trans (Ideal.radical_mono (sup_le_sup (equations_le.mpr haP) le_rfl))

end TruthMines.HodgeChernLifting
