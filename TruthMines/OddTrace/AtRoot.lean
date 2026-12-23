module

public import TruthMines.OddTrace.Radicals

/-!
# Injectivity of evaluation at a generic square root

For an embedding of the base ring into a field, nontriviality of the
image square class ensures injectivity on the quadratic coordinate
ring. The conclusion does not depend on the choice of square root.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open QuadraticAlgebra

variable {R F L : Type*} [CommRing R] [Field F] [Field L] [Algebra F L]

def extend (f : R →+* F) {a : R} {u : L} (h : u^2 = algebraMap F L (f a)) :
    QuadraticAlgebra R a 0 →+* L :=
  let g : QuadraticAlgebra F (f a) (f 0) →ₐ[F] L :=
    lift ⟨u,by simp [Algebra.smul_def,←sq,h]⟩
  g.toRingHom.comp (mapRingHom f a 0)

variable {f : R →+* F} {a : R} {u : L} (h : u^2 = algebraMap F L (f a))

theorem extend_apply (z : QuadraticAlgebra R a 0) :
    extend f h z = algebraMap F L (f z.re) + algebraMap F L (f z.im)*u := by
  change f z.re • (1:L) + f z.im • u = _
  rw [Algebra.smul_def,Algebra.smul_def,mul_one]

theorem extend_injective (hf : Function.Injective f) (ha : ¬ IsSquare (f a)) :
    Function.Injective (extend f h) := by
  let _ : Fact (∀ r, r ^ 2 ≠ f a + f 0 * r) :=
    ⟨fun r hr => ha ⟨r,by simpa [sq] using hr.symm⟩⟩
  let g : QuadraticAlgebra F (f a) (f 0) →ₐ[F] L :=
    lift ⟨u,by simp [Algebra.smul_def,←sq,h]⟩
  exact g.injective.comp (mapRingHom_injective f a 0 hf)

end Graph

end Twist

end

end TruthMines.OddTrace
