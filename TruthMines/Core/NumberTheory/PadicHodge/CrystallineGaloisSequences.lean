module

public import TruthMines.Core.NumberTheory.PadicHodge.CrystallineFundamentalSequence

/-!
# Galois representations in the crystalline fundamental exact sequences

The actual algebraic Tate twist, subrepresentations and quotient representation
turn the exact linear sequences into Galois-equivariant sequences.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal Finset Filter IsLocalRing TruthMines.Core.NumberTheory.Arith.Local
open scoped TruthMines.Core.NumberTheory.Arith.Local

variable (p : ℕ) [Fact p.Prime]

local notation "C" => ℂ_[p]
local notation "O" => integers C
local notation "B" => BDeRham O p
local notation "D" => BCris p C
local notation "FilZ" => crystallineFiltrationZ p
local notation "Be" => crystallineBe p

/-! The actual algebraic representations of the Galois group on the Tate
line, filtered periods, fixed crystalline periods, and de Rham quotient. -/

/-- The cyclotomic Tate line, in the scalar trivialization used in the
filtered sequence. -/
noncomputable def crystallineTateLineRepresentation (r : ℤ) :
    Representation ℚ_[p] (GQp p) ℚ_[p] where
  toFun g := LinearMap.mulLeft ℚ_[p] (((cyc p g : ℤ_[p]) : ℚ_[p])^r)
  map_one' := by
    apply LinearMap.ext
    intro x
    change ((cyc p (1 : GQp p) : ℤ_[p]) : ℚ_[p])^r*x = x
    rw [map_one,Units.val_one,PadicInt.coe_one,one_zpow,one_mul]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change ((cyc p (g*h) : ℤ_[p]) : ℚ_[p])^r*x =
      ((cyc p g : ℤ_[p]) : ℚ_[p])^r*(((cyc p h : ℤ_[p]) : ℚ_[p])^r*x)
    rw [map_mul,Units.val_mul,PadicInt.coe_mul,mul_zpow,mul_assoc]

/-- The restricted actual Galois representation on the crystalline
filtered piece. -/
noncomputable def crystallineFiltrationRepresentation (r : ℤ) :
    Representation ℚ_[p] (GQp p) (FilZ r) :=
  (Representation.ofDistribMulAction ℚ_[p] (GQp p) D).subrepresentation
    (FilZ r) (fun g _ hx => crystallineFiltrationZ_smul_mem p r g hx)

/-- The restricted actual Galois representation on fixed crystalline
periods. -/
noncomputable def crystallineBeRepresentation :
    Representation ℚ_[p] (GQp p) Be :=
  (Representation.ofDistribMulAction ℚ_[p] (GQp p) D).subrepresentation
    (crystallineBe p).toSubmodule (fun g _ hx => crystallineBe_smul_mem p g hx)

/-- The induced actual Galois representation on B_dR/B_dR^+. -/
noncomputable def deRhamQuotientRepresentation :
    Representation ℚ_[p] (GQp p) (B ⧸ deRhamPlusImage p) :=
  (Representation.ofDistribMulAction ℚ_[p] (GQp p) B).quotient
    (deRhamPlusImage p) (fun g _ hx => deRhamPlusImage_smul_mem p g hx)

/-- The first map of the filtered exact sequence intertwines the Tate
representation and the actual filtered crystalline representation. -/
theorem crystallineTateInclusion_intertwines (r : ℤ) (g : GQp p) (a : ℚ_[p]) :
    crystallineFiltrationRepresentation p r g (crystallineTateInclusion p r a) =
      crystallineTateInclusion p r (crystallineTateLineRepresentation p r g a) :=
  Subtype.ext (crystallineTateInclusion_galois p r g a)

/-- The last map of the filtered exact sequence intertwines the actual
filtered and full crystalline representations. -/
theorem crystallineFrobeniusDifference_intertwines (r : ℤ) (g : GQp p) (x : FilZ r) :
    crystallineFrobeniusDifference p r (crystallineFiltrationRepresentation p r g x) =
      (Representation.ofDistribMulAction ℚ_[p] (GQp p) D) g
        (crystallineFrobeniusDifference p r x) :=
  crystallineFrobeniusDifference_galois p r g x

/-- The scalar inclusion in the fixed-period exact sequence is invariant. -/
theorem crystallineBeScalar_galois (g : GQp p) (a : ℚ_[p]) :
    crystallineBeRepresentation p g (algebraMap ℚ_[p] Be a) =
      algebraMap ℚ_[p] Be a :=
  Subtype.ext ((forall_smul_eq_iff_bCris.mpr ⟨a,rfl⟩) g)

/-- The last map of the fixed-period exact sequence intertwines the actual
fixed-period and quotient representations. -/
theorem crystallineBeToDeRhamQuotient_intertwines (g : GQp p) (x : Be) :
    crystallineBeToDeRhamQuotient p (crystallineBeRepresentation p g x) =
      deRhamQuotientRepresentation p g (crystallineBeToDeRhamQuotient p x) :=
  crystallineBeToDeRhamQuotient_galois p g x

end TruthMines.Core.NumberTheory.PadicHodge
