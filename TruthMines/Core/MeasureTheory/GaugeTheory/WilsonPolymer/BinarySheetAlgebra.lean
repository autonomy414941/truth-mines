module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinaryMatroidPartition

/-! # Binary sheets inside a true matroid component

A sheet is a connected component of the relation identifying the two
faces of each degree-two link. The kernel consists of masks constant
on these sheets and obeying the remaining singular link equations.
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinarySupport

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L : Fin 4 → ℕ}
variable (A : Finset (Plaquette4D L))

/-- The actual incident-face set in supported coordinates. -/
def incidentFaces (e : Link4D L) : Finset A :=
  univ.filter (fun p => e ∈ univ.image (plaquetteEdge p.val))

theorem incidentFaces_card (e : Link4D L) :
    (incidentFaces A e).card = edgeMultiplicity A e := by
  classical
  simp only [incidentFaces,edgeMultiplicity,card_filter]
  exact sum_attach A (fun p => if e ∈ univ.image (plaquetteEdge p) then (1:ℕ) else 0)

theorem binaryFaceBoundary_eq_incident_sum (u : A → F₂) (e : Link4D L) :
    binaryFaceBoundary A u e = ∑ p ∈ incidentFaces A e,u p := by
  rw [incidentFaces,sum_filter]
  rfl

/-- The two faces of a degree-two link determine one sheet. -/
def sheetAdjacent (p q : A) : Prop :=
  p ≠ q ∧ ∃ e : Link4D L,incidentFaces A e = {p,q}

def sheetSetoid : Setoid A where
  r p q := Relation.EqvGen (sheetAdjacent A) p q
  iseqv := ⟨fun _ => Relation.EqvGen.refl _,fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

abbrev Sheets := Quotient (sheetSetoid A)

instance : Fintype (Sheets A) := Fintype.ofFinite _

def sheetOf (p : A) : Sheets A := Quotient.mk _ p

theorem sheetOf_eq_of_adjacent {p q : A} (h : sheetAdjacent A p q) :
    sheetOf A p = sheetOf A q := Quotient.sound (Relation.EqvGen.rel _ _ h)

theorem binaryKernel_value_eq_of_adjacent (u : binaryKernel A) {p q : A}
    (h : sheetAdjacent A p q) : u.val p = u.val q := by
  classical
  obtain ⟨hpq,e,he⟩ := h
  have hz := congrFun (LinearMap.mem_ker.mp u.property) e
  rw [binaryFaceBoundary_eq_incident_sum,he,sum_insert (by simpa using hpq),sum_singleton] at hz
  change u.val p+u.val q = 0 at hz
  have hneg (x : F₂) : -x=x := by
    apply neg_eq_of_add_eq_zero_right
    rw [← two_mul,show (2:F₂)=0 by decide,zero_mul]
  exact (hneg _).symm.trans (neg_eq_of_add_eq_zero_right hz)

theorem binaryKernel_value_eq_of_sheet (u : binaryKernel A) {p q : A}
    (h : sheetOf A p = sheetOf A q) : u.val p = u.val q := by
  have hh : Relation.EqvGen (sheetAdjacent A) p q := Quotient.exact h
  clear h
  induction hh with
  | rel p q h => exact binaryKernel_value_eq_of_adjacent A u h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Linear extension of values constant on the true sheets. -/
def sheetExtension : (Sheets A → F₂) →ₗ[F₂] (A → F₂) where
  toFun u p := u (sheetOf A p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sheetEval (u : binaryKernel A) (s : Sheets A) : F₂ :=
  Quotient.lift u.val (fun _p _q h => binaryKernel_value_eq_of_sheet A u (Quotient.sound h)) s

/-- Actual singular-link boundary on the sheet-constant masks. -/
def sheetBoundary : (Sheets A → F₂) →ₗ[F₂] (Link4D L → F₂) :=
  (binaryFaceBoundary A).comp (sheetExtension A)

/-- The native parity kernel is the kernel of the sheet boundary. -/
def binaryKernelEquivSheets : binaryKernel A ≃ₗ[F₂] (sheetBoundary A).ker where
  toFun u := ⟨sheetEval A u,by
    apply LinearMap.mem_ker.mpr
    change binaryFaceBoundary A (fun p => sheetEval A u (sheetOf A p)) = 0
    exact LinearMap.mem_ker.mp u.property⟩
  invFun u := ⟨sheetExtension A u.val,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp u.property)⟩
  left_inv u := by apply Subtype.ext; rfl
  right_inv u := by
    apply Subtype.ext
    funext s
    obtain ⟨p,rfl⟩ := Quotient.exists_rep s
    rfl
  map_add' u v := by
    apply Subtype.ext
    funext s
    obtain ⟨p,rfl⟩ := Quotient.exists_rep s
    rfl
  map_smul' r u := by
    apply Subtype.ext
    funext s
    obtain ⟨p,rfl⟩ := Quotient.exists_rep s
    rfl

/-- The actual indicator of a sheet in supported coordinates. -/
def sheetIndicator (s : Sheets A) : A → F₂ := by
  classical
  exact fun p => if sheetOf A p = s then 1 else 0

theorem sheetIndicator_closed_mem_stabilizer
    (hA : (1 : A → F₂) ∈ binaryKernel A) (s : Sheets A)
    (hs : sheetIndicator A s ∈ binaryKernel A) :
    sheetIndicator A s ∈ stabilizer (binaryKernel A) hA := by
  classical
  obtain ⟨p,hp⟩ := Quotient.exists_rep s
  have hp' : sheetOf A p = s := hp
  refine (mem_stabilizer _ _).mpr ⟨hs,fun v hv => ?_⟩
  have he : sheetIndicator A s*v = v p • sheetIndicator A s := by
    funext q
    by_cases hq : sheetOf A q = s
    · have he := binaryKernel_value_eq_of_sheet A ⟨v,hv⟩ (hq.trans hp'.symm)
      simpa [sheetIndicator,hq] using he
    · simp [sheetIndicator,hq]
  rw [he]
  exact (binaryKernel A).smul_mem _ hs

/-- If the stabilizer contains only constant masks and the nullity is
at least two, no single sheet is closed. -/
theorem sheetBoundary_indicator_ne_zero
    (hA : (1 : A → F₂) ∈ binaryKernel A)
    (hconnected : ∀ u : stabilizer (binaryKernel A) hA,∀ p q : A,u.val p=u.val q)
    (hk : 2 ≤ Module.finrank F₂ (binaryKernel A)) (s : Sheets A) :
    binaryFaceBoundary A (sheetIndicator A s) ≠ 0 := by
  classical
  intro hz
  let r : stabilizer (binaryKernel A) hA := ⟨sheetIndicator A s,
    sheetIndicator_closed_mem_stabilizer A hA s (LinearMap.mem_ker.mpr hz)⟩
  obtain ⟨p,hp⟩ := Quotient.exists_rep s
  have hp' : sheetOf A p = s := hp
  have hall (q : A) : sheetOf A q = s := by
    have h := hconnected r p q
    change (if sheetOf A p=s then 1 else 0 : F₂) =
      (if sheetOf A q=s then 1 else 0) at h
    by_contra hn
    simp [hp',hn] at h
  have : Subsingleton (Sheets A) := ⟨fun a b => by
    obtain ⟨q,rfl⟩ := Quotient.exists_rep a
    obtain ⟨q',rfl⟩ := Quotient.exists_rep b
    exact (hall q).trans (hall q').symm⟩
  have hr := (sheetBoundary A).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,← (binaryKernelEquivSheets A).finrank_eq] at hr
  have hc := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sheets A))
  omega

theorem sheet_count_ge_nullity_add_one
    (hA : (1 : A → F₂) ∈ binaryKernel A)
    (hconnected : ∀ u : stabilizer (binaryKernel A) hA,∀ p q : A,u.val p=u.val q)
    (hk : 2 ≤ Module.finrank F₂ (binaryKernel A)) :
    Module.finrank F₂ (binaryKernel A)+1 ≤ Fintype.card (Sheets A) := by
  classical
  have hr := (sheetBoundary A).finrank_range_add_finrank_ker
  rw [Module.finrank_pi,← (binaryKernelEquivSheets A).finrank_eq] at hr
  have hne : Nonempty (Sheets A) := Fintype.card_pos_iff.mp (by omega)
  let s := Classical.choice hne
  let z : Sheets A → F₂ := fun t => if t=s then 1 else 0
  have hz : sheetBoundary A z ≠ 0 := sheetBoundary_indicator_ne_zero A hA hconnected hk s
  have : Nontrivial (sheetBoundary A).range :=
    ⟨⟨⟨sheetBoundary A z,LinearMap.mem_range_self _ _⟩,0,fun he => hz (congrArg Subtype.val he)⟩⟩
  have hp : 0 < Module.finrank F₂ (sheetBoundary A).range := Module.finrank_pos
  omega

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
