module

public import TruthMines.OddTrace.Product
public import TruthMines.OddTrace.Match

/-!
# The kernel determined by simultaneous coordinates

For a fixed parameter value the coordinate algebra is generated over
the parameter polynomial ring by the two surface coordinates. Thus
matching their values in the two field embeddings matches the kernel
of the evaluation on the entire tensor product.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open Polynomial IntermediateField Branch

variable {k F L M : Type*} [Field k] [Field F] [Field L] [Field M]
  [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
  {P : k[X]} {j l : k} {s : F} {u v : M →+* L}
  {a a' : Point P j s L} {b b' : Point P l s L}

omit [Algebra k L] [IsScalarTower k F L] in
theorem eval_match {x y : L} (hx : Match u v x y)
    (hs : ∀ q : k[X], Match u v (algebraMap F L (aeval s q)) (algebraMap F L (aeval s q)))
    (q : Plane k) : Match u v (algebraMap F⟮x⟯ L (plane s x q))
      (algebraMap F⟮y⟯ L (plane s y q)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add,map_add,map_add,map_add]
      exact hp.add hq
  | monomial i t =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,map_mul,map_mul,
        plane_C,plane_C,map_pow,map_pow,map_pow,map_pow,plane_X,plane_X]
      exact (hs t).mul (hx.pow i)

theorem eval_constant (a : Point P j s L) (q : k[X]) :
    value a ⟨C q,0⟩ = algebraMap F L (aeval s q) := by
  rw [formula]
  change algebraMap F⟮a.x⟯ L (plane s a.x (C q)) +
    algebraMap F⟮a.x⟯ L (plane (k := k) s a.x 0)*a.y = _
  rw [plane_C,map_zero,map_zero,zero_mul,add_zero]
  rfl

theorem kernel_match (ha : ∀ q, Match u v (value a q) (value a' q))
    (hx : Match u v b.x b'.x) (hy : Match u v b.y b'.y) :
    prime a b = prime a' b' := by
  have hs : ∀ q : k[X], Match u v (algebraMap F L (aeval s q))
      (algebraMap F L (aeval s q)) := by
    intro q
    have h := ha ⟨C q,0⟩
    rwa [eval_constant,eval_constant] at h
  have hb : ∀ q, Match u v (value b q) (value b' q) := by
    intro q
    rw [formula,formula]
    exact (eval_match hx hs q.re).add ((eval_match hx hs q.im).mul hy)
  apply PrimeSpectrum.ext
  ext z
  change pair a b z = 0 ↔ pair a' b' z = 0
  suffices h : Match u v (pair a b z) (pair a' b' z) from h.zero_iff
  induction z using TensorProduct.inductionOn with
  | tmul x y => rw [pair_tmul,pair_tmul]; exact (ha x).mul (hb y)
  | add x y h₁ h₂ => rw [map_add,map_add]; exact h₁.add h₂

end Graph

end Twist

end

end TruthMines.OddTrace
