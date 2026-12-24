module

public import TruthMines.MixedRamification.TorusGraph

/-!
# Two-term comparison by graphs

The maps on weight one come from analytic homomorphisms of the actual
Kuga–Satake tori, with explicit identities on the pullback of invariant
one-forms. Their graphs are algebraic in projective coordinates. The
map on weight two still requires a separate geometric construction.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {q r : QuadraticForm ℚ V} {D C : Module.End ℚ V} {d : ℚ}

def GraphsCompare (q r : QuadraticForm ℚ V) (D C : Module.End ℚ V) (d : ℚ) (v w : V) : Prop :=
  ∃ (i j : H q ≃ₗ[ℚ] H r) (p n : H q →ₗ[ℚ] H r),
    p + n = i.toLinearMap ∧
    (∀ x u, κ q v x u = j.symm (κ r w x (p u) + κ r w (C x) (n u))) ∧
    ∀ (x y : ℝ ⊗[ℚ] V) (t : ℝ), t^2 = (d : ℝ) →
      D.baseChange ℝ x = t • x → D.baseChange ℝ y = t • y → UnitPlane q x y →
      ∃ z : ℝ, 0 < z ∧ UnitPlane r (z • x) (z • y) ∧
        PreservesComplex q r x y (z • x) (z • y) i.toLinearMap ∧
        PreservesComplex r q (z • x) (z • y) x y j.symm.toLinearMap ∧
        PreservesComplex q r x y (z • x) (z • y) p ∧
        PreservesComplex q r x y (z • x) (z • y) n ∧
        Nonempty (Frame (H q) (rotation q x y)) ∧
        Nonempty (Frame (H r) (rotation r (z • x) (z • y))) ∧
        ∀ (F : Frame (H q) (rotation q x y)) (G : Frame (H r) (rotation r (z • x) (z • y))),
          F.Realized G i.toLinearMap ∧ G.Realized F j.symm.toLinearMap ∧
            F.Realized G p ∧ F.Realized G n

theorem Compares.graphs [FiniteDimensional ℚ V] {v w : V}
    (hc : Compares q r D C d v w) : GraphsCompare q r D C d v w := by
  obtain ⟨i,j,p,n,hs,he,h⟩ := hc
  refine ⟨i,j,p,n,hs,he,fun x y t ht hx hy hu => ?_⟩
  obtain ⟨z,hz,hv,hi,hj,hp,hn⟩ := h x y t ht hx hy hu
  exact ⟨z,hz,hv,hi,hj,hp,hn,hu.frame,hv.frame,fun F G =>
    ⟨F.realized G _ hi,G.realized F _ hj,F.realized G _ hp,F.realized G _ hn⟩⟩

end KS

end

end TruthMines.MixedRamification
