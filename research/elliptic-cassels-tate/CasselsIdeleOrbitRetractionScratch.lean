import TruthMines.Core.NumberTheory.Arith.Adele.Global
import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
import CasselsNativeUnitPrimitiveScratch

set_option autoImplicit false
noncomputable section

namespace CasselsIdeleOrbitRetractionScratch

open TruthMines.Core.NumberTheory.Arith
open Filter CasselsNativeUnitPrimitiveScratch

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]
variable {A : Type} [CommGroup A] [MulDistribMulAction Gal(L/K) A]

private abbrev G := Gal(L/K)
private abbrev under (w : Place L) : Place K := w.comap (algebraMap K L)

private abbrev atPlace (w : Place L) : Idele L →* Idele L :=
  (Idele.single w).comp (Idele.eval w)

private theorem atPlace_smul (g : G (K := K) (L := L)) (w : Place L) (x : Idele L) :
    g • atPlace w x = atPlace (g • w) (g • x) := by
  change g • Idele.single w (x w) = Idele.single (g • w) ((g • x) (g • w))
  rw [Idele.smul_single,Idele.smul_apply]

variable (r : ∀ v : Place K, Place.Above (algebraMap K L) v)
variable (b : ∀ v, A →* (r v).val.Completionˣ)
variable (t : Place L → Gal(L/K))
variable (ht : ∀ w, t w • (r (under w)).val = w)

private def candidate (w : Place L) : A →* Idele L :=
  (MulDistribMulAction.toMonoidHom (Idele L) (t w)).comp
    ((Idele.single (r (under w)).val).comp
      ((b (under w)).comp (MulDistribMulAction.toMonoidHom A (t w)⁻¹)))

include ht in
private theorem candidate_atPlace (w : Place L) (a : A) :
    atPlace w (candidate r b t w a) = candidate r b t w a := by
  apply Idele.ext
  intro v
  by_cases h : v = w
  · subst v
    change Idele.single w ((candidate r b t w a) w) w = _
    rw [Idele.single_same]
  · change Idele.single w ((candidate r b t w a) w) v =
      (t w • Idele.single (r (under w)).val (b (under w) ((t w)⁻¹ • a))) v
    rw [Idele.single_ne h,Idele.smul_single]
    have hv : v ≠ t w • (r (under w)).val := fun e => h (e.trans (ht w))
    rw [Idele.single_ne hv]

variable (hStab : ∀ (v : Place K) (s : Gal(L/K)), s • (r v).val = (r v).val →
    ∀ a : A, s • Idele.single (r v).val (b v a) = Idele.single (r v).val (b v (s • a)))

include ht hStab in
private theorem candidate_smul (g : Gal(L/K)) (w : Place L) (a : A) :
    g • candidate r b t w a = candidate r b t (g • w) (g • a) := by
  let v : Place K := under w
  let p := t w
  let q := t (g • w)
  let s := q⁻¹ * (g*p)
  have hvg : under (g • w) = v := Place.comap_smul _ _
  have hp : p • (r v).val = w := ht w
  have hq : q • (r v).val = g • w := by
    have h := ht (g • w)
    rw [hvg] at h
    exact h
  have hqs : q*s = g*p := by simp [s]
  have hs : s • (r v).val = (r v).val := by
    apply (MulAction.toPerm q).injective
    change q • (s • (r v).val) = q • (r v).val
    rw [← mul_smul,hqs,mul_smul,hp,hq]
  change g • (p • Idele.single (r v).val (b v (p⁻¹ • a))) =
    q • Idele.single (r (under (g • w))).val (b (under (g • w)) (q⁻¹ • (g • a)))
  rw [hvg,← mul_smul,← hqs,mul_smul,hStab v s hs,← mul_smul]
  have he : s*p⁻¹ = q⁻¹*g := by simp [s,mul_assoc]
  rw [he,mul_smul]

private theorem transported_unit (g : Gal(L/K)) (v w : Place L)
    (b : v.Completionˣ) (hb : b ∈ v.subgroup) :
    (g • Idele.single v b) w ∈ w.subgroup := by
  rw [Idele.smul_single]
  by_cases h : w = g • v
  · subst w
    rw [Idele.single_same]
    exact (Place.mapUnits_mem (Place.comap_smul_self g v) b).2 hb
  · rw [Idele.single_ne h]
    exact one_mem _

private theorem candidate_mem (w : Place L) (a : A)
    (ha : b (under w) ((t w)⁻¹ • a) ∈ (r (under w)).val.subgroup) :
    candidate r b t w a w ∈ w.subgroup :=
  transported_unit (t w) (r (under w)).val w _ ha

/-- An equivariant homomorphism into the actual restricted product.
The local maps are given just at one representative of each place
orbit and preserve units away from the specified finite set. -/
def glue (hUnit : ∀ᶠ w : Place L in cofinite,
    ∀ a : A, b (under w) a ∈ (r (under w)).val.subgroup) : A →* Idele L where
  toFun a := ⟨fun w => candidate r b t w a w, by
    filter_upwards [hUnit] with w hw
    exact candidate_mem r b t w a (hw _)⟩
  map_one' := by
    apply Idele.ext
    intro w
    change candidate r b t w 1 w = 1
    rw [map_one]
    rfl
  map_mul' a a' := by
    apply Idele.ext
    intro w
    change candidate r b t w (a*a') w =
      candidate r b t w a w * candidate r b t w a' w
    rw [map_mul]
    rfl

include ht hStab in
theorem glue_equivariant
    (hUnit : ∀ᶠ w : Place L in cofinite, ∀ a : A, b (under w) a ∈ (r (under w)).val.subgroup)
    (g : Gal(L/K)) (a : A) :
    glue r b t hUnit (g • a) = g • glue r b t hUnit a := by
  let j := glue r b t hUnit
  have hj (w : Place L) (x : A) : atPlace w (j x) = candidate r b t w x := by
    change Idele.single w (candidate r b t w x w) = candidate r b t w x
    exact candidate_atPlace r b t ht w x
  apply Idele.ext
  intro w
  let u := g⁻¹ • w
  have hu : g • u = w := by simp [u,smul_smul]
  have he : atPlace (g • u) (j (g • a)) = atPlace (g • u) (g • j a) := by
    rw [← atPlace_smul,hj,hj,candidate_smul r b t ht hStab]
  apply Idele.single_injective w
  exact hu ▸ he

include ht in
/-- At a scalar, it is enough that the chosen local maps are correct
on the finite orbit of that scalar. This is the precise condition used
with unit-part normalization on a finite set of obstruction values. -/
theorem glue_of_scalar
    (hUnit : ∀ᶠ w : Place L in cofinite, ∀ a : A, b (under w) a ∈ (r (under w)).val.subgroup)
    (i : Lˣ →* A) (hi : ∀ (g : Gal(L/K)) u, i (g • u) = g • i u)
    (u : Lˣ)
    (hu : ∀ (v : Place K) (g : Gal(L/K)), b v (i (g • u)) = Idele.diag (g • u) (r v).val) :
    glue r b t hUnit (i u) = Idele.diag u := by
  apply Idele.ext
  intro w
  let p := t w
  let v : Place K := under w
  let w₀ := (r v).val
  have hw : p • w₀ = w := ht w
  change (p • Idele.single w₀ (b v (p⁻¹ • i u))) w = Idele.diag u w
  rw [← hi,hu,show Idele.single w₀ (Idele.diag (p⁻¹ • u) w₀) =
    atPlace w₀ (Idele.diag (p⁻¹ • u)) from rfl,atPlace_smul,hw,Idele.smul_diag]
  have h := mul_smul p p⁻¹ u
  rw [mul_inv_cancel,one_smul] at h
  change Idele.single w (Idele.diag (p • p⁻¹ • u) w) w = _
  rw [← h,Idele.single_same]

#print axioms glue_equivariant
#print axioms glue_of_scalar

end CasselsIdeleOrbitRetractionScratch
