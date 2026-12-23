import TruthMines.Core.NumberTheory.Arith.CFT.Field
import TruthMines.Core.NumberTheory.Arith.Local.ModCyc
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TruthMines.Core.NumberTheory.Arith.CFT.Dual

set_option autoImplicit false
noncomputable section

namespace CasselsNativeAuxiliaryCyclicScratch

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Transcendence
open Filter
open scoped Classical Topology

variable (K : IntermediateField ℚ ℂ) [NumberField K]

private theorem quotient_char_exists (n : ℕ) [NeZero n] :
    ∃ f : GK K →* Multiplicative (ZMod n), IsLocallyConstant f ∧ Function.Surjective f := by
  let d := Module.finrank ℚ K
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  obtain ⟨p,hp,_,hm⟩ := Nat.exists_prime_gt_modEq_one (k := n*d) 2
    (Nat.mul_ne_zero (NeZero.ne n) hd)
  letI : Fact p.Prime := ⟨hp⟩
  let H := (GK K).map (modCyc p)
  have hIdx : H.index ∣ d := by
    change H.index ∣ Module.finrank ℚ K
    rw [← index_GK K]
    exact Subgroup.index_map_dvd _ (modCyc_surjective p)
  have hC : Nat.card H * H.index = p-1 := by
    rw [Subgroup.card_mul_index,Nat.card_eq_fintype_card,ZMod.card_units]
  have hPD : n*d ∣ p-1 := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hm.symm
  obtain ⟨i,hi⟩ := hIdx
  obtain ⟨j,hj⟩ := hPD
  have hiPos : 0 < H.index := Nat.pos_of_ne_zero (fun h => by
    rw [h,Nat.zero_mul] at hi
    exact hd hi)
  have hDiv : n ∣ Nat.card H := by
    refine ⟨i*j,Nat.eq_of_mul_eq_mul_right hiPos ?_⟩
    rw [hC,hj,hi]
    ring
  let q : ZMod (Nat.card H) →+* ZMod n := ZMod.castHom hDiv _
  have hq : Function.Surjective q := by
    intro y
    exact ⟨(y.val : ZMod (Nat.card H)),by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  let r : GK K →* H :=
    ((modCyc p).comp (GK K).subtype).codRestrict H (fun g => ⟨g,g.prop,rfl⟩)
  have hr : Function.Surjective r := by
    rintro ⟨y,hy⟩
    obtain ⟨g,hg,he⟩ := Subgroup.mem_map.mp hy
    exact ⟨⟨g,hg⟩,Subtype.ext he⟩
  let e : H ≃* Multiplicative (ZMod (Nat.card H)) := (zmodCyclicMulEquiv inferInstance).symm
  let f := q.toAddMonoidHom.toMultiplicative.comp (e.toMonoidHom.comp r)
  refine ⟨f,?_,hq.comp (e.surjective.comp hr)⟩
  have hLC := isLocallyConstant_modCyc p
  rw [IsLocallyConstant.iff_eventually_eq] at hLC
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h := continuous_subtype_val.continuousAt.eventually (hLC (g : GQ))
  exact h.mono fun g' h' => congrArg (fun x : H => q.toAddMonoidHom.toMultiplicative (e x))
    (Subtype.ext h')

/-- Cyclic cyclotomic auxiliary characters of every prescribed
positive order over every number field, in the actual Galois character
type used by Core global reciprocity. -/
theorem exists_galChar_order (n : ℕ) [NeZero n] :
    ∃ χ : GalChar K, orderOf χ = n := by
  obtain ⟨f,hf,hs⟩ := quotient_char_exists K n
  let u : Multiplicative (ZMod n) := Multiplicative.ofAdd 1
  have hu : orderOf u = n := ZMod.addOrderOf_one n
  have hζ := isPrimitiveRoot_tateRoot n
  obtain ⟨j,hj⟩ := exists_char_eq u (z := tateRoot n) (by rw [hu,hζ.pow_eq_one])
  let χ : GalChar K :=
    { toMonoidHom := j.comp f
      isOpen_ker := by
        change IsOpen {g : GK K | j (f g) = 1}
        exact (hf {x | j x = 1}) }
  refine ⟨χ,Nat.dvd_antisymm ?_ ?_⟩
  · apply orderOf_dvd_of_pow_eq_one
    apply TruthMines.Core.NumberTheory.Arith.CFT.Char.ext
    intro g
    rw [TruthMines.Core.NumberTheory.Arith.CFT.Char.pow_apply,
      TruthMines.Core.NumberTheory.Arith.CFT.Char.one_apply]
    have hg : f g ^ n = 1 := by
      have hCard : Nat.card (Multiplicative (ZMod n)) = n := by
        change Nat.card (ZMod n) = n
        rw [Nat.card_eq_fintype_card,ZMod.card]
      simpa only [hCard] using (pow_card_eq_one' (x := f g))
    change j (f g) ^ n = 1
    rw [← map_pow,hg,map_one]
  · obtain ⟨g,hg⟩ := hs u
    have he : χ g = tateRoot n := by change j (f g) = _; rw [hg,hj]
    apply hζ.dvd_of_pow_eq_one
    rw [← he]
    have h := congrArg (fun χ : GalChar K => χ g) (pow_orderOf_eq_one χ)
    simpa only [TruthMines.Core.NumberTheory.Arith.CFT.Char.pow_apply,TruthMines.Core.NumberTheory.Arith.CFT.Char.one_apply] using h

#print axioms exists_galChar_order

end CasselsNativeAuxiliaryCyclicScratch
