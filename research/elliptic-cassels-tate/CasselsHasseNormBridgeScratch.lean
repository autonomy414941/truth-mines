import TruthMines.Core.NumberTheory.Arith.CFT.HasseNorm
import TruthMines.Core.NumberTheory.Arith.CFT.Lower
import TruthMines.Core.NumberTheory.Arith.Prime.Chebotarev
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Arith.Adele.Global
import TruthMines.Core.NumberTheory.Arith.Place.Unramified
import TruthMines.Core.NumberTheory.Arith.CFT.LocalIndex
import TruthMines.Core.NumberTheory.Arith.Herbrand

set_option autoImplicit false

noncomputable section

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open Place Filter Subgroup
open scoped Classical BigOperators

namespace CasselsHasseNormScratch

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]

local notation "i" => algebraMap K L

theorem cyclic_norm_index :
    ((Idele.diag (K := K)).range ⊔ (Idele.normMap (algebraMap K L)).range).index =
      Module.finrank K L := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hb := NormBound.assemblyStep K L
  obtain ⟨hn,hd⟩ := hb.index
  exact (UpperNorm.assemblyStep K L hb.isOpen).antisymm
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)

/-- Reuse the consolidated all-place norm theorem on native Core completions. -/
theorem cyclic_hasse_norm (a : Kˣ) :
    a ∈ (Units.map (Algebra.norm K) : Lˣ →* Kˣ).range ↔
      ∀ v w (h : (w : Place L).comap (algebraMap K L) = v),
        Idele.diag a v ∈ (Place.normMap h).range :=
  TruthMines.Core.NumberTheory.Arith.CFT.cyclic_hasse_norm_iff a

omit [IsCyclic Gal(L/K)] in
/-- A principal Galois norm of an idèle descends as a principal norm.
This comparison does not use Hasse's norm theorem. -/
theorem principal_galois_norm_descends (y : Idele L)
    (h : (∏ g : Gal(L/K), g • y) ∈ (Idele.diag (K := L)).range) :
    ∃ a : Kˣ, Idele.normMap (algebraMap K L) y = Idele.diag a := by
  obtain ⟨b,hb⟩ := h
  have hb' : Idele.map i (Idele.normMap i y) = Idele.diag b :=
    (Idele.map_normMap K y).trans hb.symm
  have hbfix : b ∈ (MAction.field K L).fixed := by
    intro g
    apply Idele.diag_injective
    change Idele.diag (g • b) = Idele.diag b
    rw [← Idele.smul_diag,← hb',Idele.smul_map]
  rw [MAction.field_fixed] at hbfix
  obtain ⟨a,ha⟩ := hbfix
  refine ⟨a,Idele.map_injective i ?_⟩
  rw [hb',Idele.map_diag,ha]

/-- Every norm-one class in the actual cyclic idèle class quotient has a
norm-one idèle representative, with an explicit principal adjustment. -/
theorem norm_one_idele_lift (y : Idele L)
    (h : (∏ g : Gal(L/K), g • y) ∈ (Idele.diag (K := L)).range) :
    ∃ b : Lˣ, ∏ g : Gal(L/K), g • (y / Idele.diag b) = 1 := by
  obtain ⟨a,ha⟩ := principal_galois_norm_descends (K := K) y h
  obtain ⟨b,hb⟩ := (cyclic_hasse_norm (L := L) a).2
    ((mem_norm_id (L := L) (Idele.diag a)).1 ⟨y,ha⟩)
  refine ⟨b,?_⟩
  have hNorm : Idele.normMap i (y / Idele.diag b) = 1 := by
    rw [map_div,Idele.normMap_diag,ha,hb,div_self']
  rw [← Idele.map_normMap K (y / Idele.diag b),hNorm,map_one]

#print axioms cyclic_hasse_norm
#print axioms norm_one_idele_lift

end CasselsHasseNormScratch
