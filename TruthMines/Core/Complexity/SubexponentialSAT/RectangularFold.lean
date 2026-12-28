module

public import TruthMines.Core.Complexity.SubexponentialSAT.ScanIncidenceLayout

/-! Fold the actual incidence and factor sets over physical array
addresses. The bitmap gates absent addresses to exactly zero for sums
and one for products. These identities justify the runtime scans. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset Sparsification
open scoped BigOperators Classical

theorem rectSum {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) {R : Type} [AddCommMonoid R]
    (f : LiteralIndex G→R) (F : Fin ((clauseBase (2*d))^k*(2*d))→R)
    (he : ∀ i,f i=F (incidenceSlot (k:=k) hd G hw i).val) :
    (∑ i,f i)=∑ j,if rectActive (k:=k) G j=true then F j else 0 := by
  let e := rectActiveEquiv (k:=k) hd G hw
  calc
    _ = ∑ i : LiteralIndex G,F (e i).val := sum_congr rfl (fun i _ => he i)
    _ = ∑ i : {i : Fin ((clauseBase (2*d))^k*(2*d)) // rectActive (k:=k) G i=true},F i.val := Equiv.sum_comp e (fun i => F i.val)
    _ = ∑ j,if rectActive (k:=k) G j=true then F j else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by intro; simp) F).symm

theorem rectProd {d k : ℕ} (hd : 0 < d) (G : ClauseFamily (Fin d×Bool))
    (hw : ∀ c∈G,c.card≤k) {R : Type} [CommMonoid R]
    (f : LiteralIndex G→R) (F : Fin ((clauseBase (2*d))^k*(2*d))→R)
    (he : ∀ i,f i=F (incidenceSlot (k:=k) hd G hw i).val) :
    (∏ i,f i)=∏ j,if rectActive (k:=k) G j=true then F j else 1 := by
  let e := rectActiveEquiv (k:=k) hd G hw
  calc
    _ = ∏ i : LiteralIndex G,F (e i).val := prod_congr rfl (fun i _ => he i)
    _ = ∏ i : {i : Fin ((clauseBase (2*d))^k*(2*d)) // rectActive (k:=k) G i=true},F i.val := Equiv.prod_comp e (fun i => F i.val)
    _ = ∏ j,if rectActive (k:=k) G j=true then F j else 1 := by
      rw [← Finset.prod_filter]
      exact (Finset.prod_subtype _ (by intro; simp) F).symm

abbrev ActiveFactor {d k : ℕ} (G : ClauseFamily (Fin d×Bool)) :=
  {c : Fin ((clauseBase (2*d))^k) // c.val∈familyCodes k (indexedFamily G)}

noncomputable def factorSlot {d k : ℕ} (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k) :
    ClauseIndex G→ActiveFactor (k:=k) G := fun c =>
  ⟨factorCode G hw c,mem_image.mpr ⟨c.val.map (signedIndex d).toEmbedding,
    mem_image.mpr ⟨c.val,c.prop,rfl⟩,rfl⟩⟩

noncomputable def factorSlotEquiv {d k : ℕ} (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k) :
    ClauseIndex G≃ActiveFactor (k:=k) G :=
  Equiv.ofBijective (factorSlot G hw) ⟨fun _ _ h => (factorCode G hw).injective (congrArg Subtype.val h),by
    intro c
    obtain ⟨D,hD,he⟩ := mem_image.mp c.prop
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hD
    exact ⟨⟨C,hC⟩,Subtype.ext (Fin.ext he)⟩⟩

theorem factorProd {d k : ℕ} (G : ClauseFamily (Fin d×Bool)) (hw : ∀ c∈G,c.card≤k)
    {R : Type} [CommMonoid R] (f : ClauseIndex G→R) (F : Fin ((clauseBase (2*d))^k)→R)
    (he : ∀ c,f c=F (factorCode G hw c)) :
    (∏ c,f c)=∏ j,if j.val∈familyCodes k (indexedFamily G) then F j else 1 := by
  let e := factorSlotEquiv (k:=k) G hw
  calc
    _ = ∏ c : ClauseIndex G,F (e c).val := prod_congr rfl (fun c _ => he c)
    _ = ∏ c : ActiveFactor (k:=k) G,F c.val := Equiv.prod_comp e (fun i => F i.val)
    _ = ∏ j,if j.val∈familyCodes k (indexedFamily G) then F j else 1 := by
      rw [← Finset.prod_filter]
      exact (Finset.prod_subtype _ (by intro; simp) F).symm

end TruthMines.Core.Complexity.SubexponentialSAT
