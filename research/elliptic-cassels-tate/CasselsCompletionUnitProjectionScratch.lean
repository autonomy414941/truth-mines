import TruthMines.Core.NumberTheory.Arith.Adele.Global
import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal

set_option autoImplicit false
noncomputable section

namespace CasselsCompletionUnitProjectionScratch

open TruthMines.Core.NumberTheory.Arith
open NumberField Place Filter
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

private abbrev i := algebraMap K L

/-- The image of a uniformizer of the base completion. -/
def relativeUniformizer (w : FinPlace L) : (Place.fin w).Completionˣ :=
  Place.mapUnits (FinPlace.over (i := i (K := K) (L := L)) rfl)
    (w.comap (i (K := K) (L := L))).uniformizer

theorem relativeUniformizer_ord (w : FinPlace L) :
    w.ord (relativeUniformizer (K := K) w) = w.relE (algebraMap K L) := by
  unfold relativeUniformizer
  rw [FinPlace.ord_mapUnits,FinPlace.ord_uniformizer,mul_one]

/-- Normalize with the actual completion algebra, before applying
the ambient RestrictedProduct construction. -/
def finiteProjection (w : FinPlace L) : (Place.fin w).Completionˣ →* (Place.fin w).Completionˣ where
  toFun x := x * relativeUniformizer (K := K) w ^ (- w.ord x)
  map_one' := by simp
  map_mul' x y := by
    rw [FinPlace.ord_mul,neg_add,zpow_add]
    ac_rfl

private theorem ord_eq_zero_iff_mem (w : FinPlace L) (x : (Place.fin w).Completionˣ) :
    w.ord x = 0 ↔ x ∈ (Place.fin w).subgroup := by
  rw [FinPlace.ord_eq_iff,Place.mem_subgroup_fin,neg_zero,zpow_zero]

theorem finiteProjection_fix_units (w : FinPlace L) (x : (Place.fin w).Completionˣ)
    (hx : x ∈ (Place.fin w).subgroup) : finiteProjection (K := K) w x = x := by
  change x * relativeUniformizer (K := K) w ^ (- w.ord x) = _
  rw [(ord_eq_zero_iff_mem w x).2 hx,neg_zero,zpow_zero,mul_one]

theorem finiteProjection_mem_units (w : FinPlace L) (he : w.relE (algebraMap K L) = 1)
    (x : (Place.fin w).Completionˣ) : finiteProjection (K := K) w x ∈ (Place.fin w).subgroup := by
  apply (ord_eq_zero_iff_mem w _).1
  change w.ord (x * relativeUniformizer (K := K) w ^ (- w.ord x)) = 0
  rw [FinPlace.ord_mul,FinPlace.ord_zpow,relativeUniformizer_ord,he,Nat.cast_one,mul_one,add_neg_cancel]

private theorem relativeUniformizer_fixed [IsGalois K L]
    (w : FinPlace L) (g : Gal(L/K)) (h : (Place.fin w).comap (g : L →+* L) = Place.fin w) :
    Place.mapUnits h (relativeUniformizer (K := K) w) = relativeUniformizer (K := K) w := by
  let v := w.comap (i (K := K) (L := L))
  let hw : (Place.fin w).comap (i (K := K) (L := L)) = Place.fin v := FinPlace.over rfl
  have he : (g : L →+* L).comp (algebraMap K L) = algebraMap K L :=
    RingHom.ext g.commutes
  change Place.mapUnits h (Place.mapUnits hw v.uniformizer) = Place.mapUnits hw v.uniformizer
  rw [← Place.mapUnits_comp hw h,Place.mapUnits_congr he (Place.comap_comp_eq hw h) hw]

theorem finiteProjection_equivariant [IsGalois K L]
    (w : FinPlace L) (g : Gal(L/K)) (h : (Place.fin w).comap (g : L →+* L) = Place.fin w)
    (x : (Place.fin w).Completionˣ) :
    finiteProjection (K := K) w (Place.mapUnits h x) =
      Place.mapUnits h (finiteProjection (K := K) w x) := by
  have ho : w.ord (Place.mapUnits h x) = w.ord x := by
    have hr : w.relE (g : L →+* L) = 1 := FinPlace.relE_equiv g.toRingEquiv w
    rw [FinPlace.ord_mapUnits,hr,Nat.cast_one,one_mul]
  change Place.mapUnits h x * relativeUniformizer (K := K) w ^ (-w.ord (Place.mapUnits h x)) =
    Place.mapUnits h (x * relativeUniformizer (K := K) w ^ (-w.ord x))
  rw [ho,map_mul,map_zpow,relativeUniformizer_fixed w g h]

/-- At good finite places the conditional projection puts all values
in the local unit group; at other places it is just the identity. -/
def Good (S : Finset Lˣ) : Place L → Prop
  | .fin w => w.relE (algebraMap K L) = 1 ∧ ∀ x ∈ S, Idele.diag x (Place.fin w) ∈ (Place.fin w).subgroup
  | .inf _ => True

def projection (S : Finset Lˣ) (w : Place L) : w.Completionˣ →* w.Completionˣ :=
  match w with
  | .fin u => if Good (K := K) S (.fin u) then finiteProjection (K := K) u else MonoidHom.id _
  | .inf _ => MonoidHom.id _

theorem projection_preserves_scalar (S : Finset Lˣ) (w : Place L) (x : Lˣ) (hx : x ∈ S) :
    projection (K := K) S w (Idele.diag x w) = Idele.diag x w := by
  cases w with
  | inf w => rfl
  | fin w =>
    simp only [projection]
    split
    · rename_i h
      exact finiteProjection_fix_units w _ (h.2 x hx)
    · rfl

theorem projection_units_of_good (S : Finset Lˣ) (w : Place L) (h : Good (K := K) S w)
    (x : w.Completionˣ) : projection (K := K) S w x ∈ w.subgroup := by
  cases w with
  | inf w => rw [Place.subgroup_inf]; exact Subgroup.mem_top _
  | fin w =>
    simp only [projection]
    rw [if_pos h]
    exact finiteProjection_mem_units w h.1 x

theorem projection_equivariant [IsGalois K L]
    (S : Finset Lˣ) (w : Place L) (g : Gal(L/K)) (h : w.comap (g : L →+* L) = w) (x : w.Completionˣ) :
    projection (K := K) S w (Place.mapUnits h x) =
      Place.mapUnits h (projection (K := K) S w x) := by
  cases w with
  | inf w => rfl
  | fin w =>
    simp only [projection]
    by_cases hG : Good (K := K) S (Place.fin w)
    · rw [if_pos hG]
      exact finiteProjection_equivariant w g h x
    · rw [if_neg hG]
      rfl

/-- Finitely many scalars are units simultaneously outside finitely
many places; unramifiedness is imposed only there. -/
theorem good_eventually (S : Finset Lˣ) : ∀ᶠ w : Place L in cofinite, Good (K := K) S w := by
  have hS : ∀ᶠ w : Place L in cofinite, ∀ x ∈ S, Idele.diag x w ∈ w.subgroup := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      filter_upwards [(Idele.diag x).eventually_mem,ih] with w hw hwS
      intro u hu
      rcases Finset.mem_insert.mp hu with h | h
      · simpa only [h] using hw
      · exact hwS u h
  have hE := (FinPlace.eventually_relE (algebraMap K L))
  have hGoodE : ( {w : FinPlace L | w.relE (algebraMap K L) ≠ 1} : Set (FinPlace L)).Finite := hE
  have hW : ∀ᶠ w : Place L in cofinite,
      match w with | .fin v => v.relE (algebraMap K L) = 1 | .inf _ => True := by
    apply (hGoodE.image Place.fin).subset
    intro w hw
    cases w with
    | inf w => exact (hw trivial).elim
    | fin w => exact ⟨w,hw,rfl⟩
  filter_upwards [hW,hS] with w hw hS
  cases w with
  | inf w => trivial
  | fin w => exact ⟨hw,hS⟩

#print axioms projection_equivariant
#print axioms projection_preserves_scalar
#print axioms good_eventually

end CasselsCompletionUnitProjectionScratch
