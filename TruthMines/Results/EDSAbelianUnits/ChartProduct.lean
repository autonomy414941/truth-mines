module

public import TruthMines.Results.EDSAbelianUnits.FibreAction
public import TruthMines.Results.EDSAbelianUnits.OrbitProduct
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A connected Abelian code orbit is a Cartesian product of the
projections to the orbits of its coordinate names. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.ChartProduct

open TruthMines.Results.EDSAbelianUnits.FibreAction
open TruthMines.Results.EDSAbelianUnits.OrbitProduct

variable {G P I V : Type*} [CommGroup G]

structure CoordinateAction (G P I V : Type*) [CommGroup G] where
  point : G →* Equiv.Perm P
  slot : G →* Equiv.Perm I
  read : P → I → V
  same_read : ∀ g i x y, read (point g x) (slot g i) = read (point g y) (slot g i) ↔
    read x i = read y i

variable (M : CoordinateAction G P I V)

def slotSetoid : Setoid I where
  r i j := ∃ g : G, M.slot g i = j
  iseqv := {
    refl i := ⟨1,by simp⟩
    symm := by
      rintro i j ⟨g,rfl⟩
      exact ⟨g⁻¹,inv_cancel M.slot g i⟩
    trans := by
      rintro i j k ⟨g,rfl⟩ ⟨h,rfl⟩
      exact ⟨h*g, by rw [map_mul]; rfl⟩
  }

abbrev Aggregate := Quotient (slotSetoid M)

def name (i : I) : Aggregate M := Quotient.mk (slotSetoid M) i

@[simp] theorem name_slot (g : G) (i : I) : name M (M.slot g i) = name M i :=
  Quotient.sound ⟨g⁻¹,inv_cancel M.slot g i⟩

def Agree (o : Aggregate M) (x y : P) : Prop :=
  ∀ i, name M i = o → M.read x i = M.read y i

theorem agree_translate (o : Aggregate M) (g : G) (x y : P) :
    Agree M o (M.point g x) (M.point g y) ↔ Agree M o x y := by
  constructor
  · intro h i hi
    exact (M.same_read g i x y).1 (h _ ((name_slot M g i).trans hi))
  · intro h j hj
    obtain ⟨i,rfl⟩ := (M.slot g).surjective j
    exact (M.same_read g i x y).2 (h i (by simpa only [name_slot] using hj))

def aggStabilizer (p : P) (o : Aggregate M) : Subgroup G where
  carrier := {g | Agree M o (M.point g p) p}
  one_mem' := by
    change Agree M o (M.point 1 p) p
    simp [Agree]
  mul_mem' := by
    intro g h hg hh
    change Agree M o (M.point g p) p at hg
    change Agree M o (M.point h p) p at hh
    change Agree M o (M.point (g*h) p) p
    rw [map_mul]
    change Agree M o (M.point g (M.point h p)) p
    intro i hi
    exact (((agree_translate M o g _ _).2 hh) i hi).trans (hg i hi)
  inv_mem' := by
    intro g hg
    change Agree M o (M.point g p) p at hg
    change Agree M o (M.point g⁻¹ p) p
    apply (agree_translate M o g _ _).1
    rw [cancel_inv]
    exact fun i hi => (hg i hi).symm

def codeHom (p : P) : G →* ∀ o : Aggregate M, G ⧸ aggStabilizer M p o where
  toFun g o := QuotientGroup.mk' (aggStabilizer M p o) g
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem codeHom_eq_one (p : P) (g : G) (o : Aggregate M) :
    codeHom M p g o = 1 ↔ Agree M o (M.point g p) p :=
  QuotientGroup.eq_one_iff g

theorem codeHom_eq (p : P) (g h : G) (o : Aggregate M) :
    codeHom M p g o = codeHom M p h o ↔ Agree M o (M.point g p) (M.point h p) := by
  change ((g : G ⧸ aggStabilizer M p o) = (h : G ⧸ aggStabilizer M p o)) ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  change Agree M o (M.point (g/h) p) p ↔ _
  rw [← agree_translate M o h]
  have he : M.point h (M.point (g/h) p) = M.point g p := by
    change (M.point h * M.point (g/h)) p = M.point g p
    rw [← map_mul, div_eq_mul_inv, mul_left_comm, mul_inv_cancel, mul_one]
  rw [he]

def Edge (x y : P) : Prop := ∃ i, ∀ j, j ≠ i → M.read x j = M.read y j

theorem edge_axis (p : P) (hTrans : ∀ x y : P, ∃ g, M.point g x = y)
    {x y : P} (hEdge : Edge M x y) :
    ∃ g, M.point g x = y ∧ Axis (codeHom M p) g := by
  obtain ⟨g,hg⟩ := hTrans x y
  obtain ⟨k,hk⟩ := hTrans p x
  obtain ⟨i,hi⟩ := hEdge
  refine ⟨g,hg, name M i, fun o ho => (codeHom_eq_one M p g o).2 ?_⟩
  apply (agree_translate M o k _ _).1
  have he : M.point k (M.point g p) = y := by
    change (M.point k * M.point g) p = y
    rw [← map_mul,mul_comm k g,map_mul]
    change M.point g (M.point k p) = y
    rw [hk,hg]
  rw [he,hk]
  exact fun j hj => (hi j (fun hji => ho (hji ▸ hj.symm))).symm

theorem axis_generates [Nonempty I] (p : P) (hTrans : ∀ x y : P, ∃ g, M.point g x = y)
    (hConn : ∀ x : P, Relation.ReflTransGen (Edge M) p x) :
    Subgroup.closure {g | Axis (codeHom M p) g} = ⊤ := by
  let L := Subgroup.closure {g | Axis (codeHom M p) g}
  have liftPath (x : P) (hx : Relation.ReflTransGen (Edge M) p x) :
      ∃ g ∈ L, M.point g p = x := by
    induction hx with
    | refl => exact ⟨1,L.one_mem,by simp⟩
    | @tail x y _ hxy ih =>
      obtain ⟨k,hk,hk'⟩ := ih
      obtain ⟨g,hg,hAxis⟩ := edge_axis M p hTrans hxy
      refine ⟨g*k, L.mul_mem (Subgroup.subset_closure hAxis) hk, ?_⟩
      rw [map_mul]
      change M.point g (M.point k p) = y
      rw [hk',hg]
  apply top_unique
  intro g _
  obtain ⟨k,hk,hEq⟩ := liftPath (M.point g p) (hConn _)
  have hv : M.point (k⁻¹*g) p = p := by
    rw [map_mul]
    change M.point k⁻¹ (M.point g p) = p
    rw [← hEq,inv_cancel]
  obtain ⟨i⟩ := ‹Nonempty I›
  have ha : Axis (codeHom M p) (k⁻¹*g) :=
    ⟨name M i,fun o _ => (codeHom_eq_one M p _ o).2
      (fun j _ => by rw [hv])⟩
  have hm := L.mul_mem hk (Subgroup.subset_closure ha)
  simpa [L,← mul_assoc] using hm

theorem amalgamate [Fintype I] [Nonempty I] (p : P)
    (hTrans : ∀ x y : P, ∃ g, M.point g x = y)
    (hConn : ∀ x : P, Relation.ReflTransGen (Edge M) p x)
    (pick : Aggregate M → P) : ∃ x, ∀ o, Agree M o x (pick o) := by
  classical
  let : Fintype (Aggregate M) := Fintype.ofFinite _
  have hSurj := surjective_of_axis_generators (codeHom M p) (axis_generates M p hTrans hConn)
    (fun o => QuotientGroup.mk'_surjective (aggStabilizer M p o))
  have he (o : Aggregate M) : ∃ g, M.point g p = pick o := hTrans p (pick o)
  let g (o : Aggregate M) := Classical.choose (he o)
  obtain ⟨h,hh⟩ := hSurj (fun o => codeHom M p (g o) o)
  refine ⟨M.point h p,fun o => ?_⟩
  have hg : M.point (g o) p = pick o := Classical.choose_spec (he o)
  rw [← hg]
  exact (codeHom_eq M p h (g o) o).1 (congrFun hh o)

end TruthMines.Results.EDSAbelianUnits.ChartProduct
