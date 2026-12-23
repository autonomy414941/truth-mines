module

public import TruthMines.OddTrace.ResidueDegree

/-!
# Residue degree at the kernel of an algebra homomorphism
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace AffineDegree

open AlgebraicGeometry CategoryTheory

universe u v

variable {A B k L : Type u} [CommRing A] [CommRing B] [Field k]
  [Algebra k A] [Algebra k B] [Field L] [Algebra k L]

def point (f : B →ₐ[k] L) : Spec (CommRingCat.of B) :=
  (⟨RingHom.ker f,RingHom.ker_isPrime _⟩ : PrimeSpectrum B)

theorem of_algebra (g : A →ₐ[k] B) (f : B →ₐ[k] L)
    (F : Type v) [Field F] [Algebra F L] (E : IntermediateField F L)
    (hl : Subfield.closure (Set.range (f.comp g)) = (algebraMap F L).fieldRange)
    (hu : Subfield.closure (Set.range f) = E.toSubfield) :
    (Spec.map (CommRingCat.ofHom g.toRingHom)).residueDegree (point f) =
      Module.finrank F E := by
  have h : point f = Spec.map (CommRingCat.ofHom f.toRingHom) (zeroPoint L) := by
    apply PrimeSpectrum.ext
    rfl
  rw [h]
  exact residue_degree _ _ F E hl hu

end AffineDegree

end Twist

end

end TruthMines.OddTrace
