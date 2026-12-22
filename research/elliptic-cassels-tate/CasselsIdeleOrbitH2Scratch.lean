import CasselsActualIdeleSequenceScratch
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

set_option autoImplicit false
noncomputable section

namespace CasselsIdeleOrbitH2Scratch

open TruthMines.Core.NumberTheory.Arith
open CasselsActualIdeleSequenceScratch
open Filter

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]

private abbrev J (L : Type) [Field L] [NumberField L] := Additive (Idele L)

private abbrev act (g : Gal(L/K)) : J L →ₗ[ℤ] J L := (ideleRep K L).ρ g

private theorem act_act (g h : Gal(L/K)) (x : J L) :
    act g (act h x) = act (g*h) x := by
  change Additive.ofMul (g • h • x.toMul) = Additive.ofMul ((g*h) • x.toMul)
  rw [mul_smul]

private def onePlace (w : Place L) : J L →+ J L :=
  ((Idele.single w).comp (Idele.eval w)).toAdditive

private theorem act_onePlace (g : Gal(L/K)) (w : Place L) (x : J L) :
    act g (onePlace w x) = onePlace (g • w) (act g x) := by
  apply Additive.toMul.injective
  change g • Idele.single w (x.toMul w) = Idele.single (g • w) ((g • x.toMul) (g • w))
  rw [Idele.smul_single,Idele.smul_apply]

private abbrev under (w : Place L) := w.comap (algebraMap K L)

variable (r : ∀ v : Place K, Place.Above (algebraMap K L) v)
variable (t : Place L → Gal(L/K))
variable (ht : ∀ w, t w • (r (under w)).val = w)
variable (c : Gal(L/K) → Gal(L/K) → J L)
variable (hc : ∀ a b d, c a b + c (a*b) d = act a (c b d) + c a (b*d))
variable (u : (v : Place K) → Gal(L/K) → (r v).val.Completionˣ)

private def localLift (v : Place K) (s : Gal(L/K)) : J L :=
  Additive.ofMul (Idele.single (r v).val (u v s))

variable (hu : ∀ (v : Place K) (a b : Gal(L/K)),
    a • (r v).val = (r v).val → b • (r v).val = (r v).val →
    localLift r u v a + act a (localLift r u v b) - localLift r u v (a*b) =
      onePlace (r v).val (c a b))

private def residualAut (g : Gal(L/K)) (w : Place L) : Gal(L/K) :=
  (t (g • w))⁻¹ * (g * t w)

private theorem t_residualAut (g : Gal(L/K)) (w : Place L) :
    t (g • w) * residualAut t g w = g * t w := by simp [residualAut]

private def candidate (g : Gal(L/K)) (w : Place L) : J L :=
  act (t (g • w)) (localLift r u (under w) (residualAut t g w)) +
    onePlace (g • w) (c g (t w)) -
    onePlace (g • w) (c (t (g • w)) (residualAut t g w))

include ht in
private theorem residualAut_fixes (g : Gal(L/K)) (w : Place L) :
    residualAut t g w • (r (under w)).val = (r (under w)).val := by
  have h := ht (g • w)
  change t (g • w) • (r ((g • w).comap (algebraMap K L))).val = g • w at h
  rw [Place.comap_smul] at h
  apply (MulAction.toPerm (t (g • w))).injective
  change t (g • w) • (residualAut t g w • (r (under w)).val) =
    t (g • w) • (r (under w)).val
  rw [← mul_smul,t_residualAut,mul_smul,ht,h]

private theorem residualAut_mul (g h : Gal(L/K)) (w : Place L) :
    residualAut t (g*h) w = residualAut t g (h • w) * residualAut t h w := by
  simp only [residualAut,mul_smul]
  group

include hc in
private theorem c_at (x : Place L) (g h k : Gal(L/K)) :
    onePlace x (c g h) + onePlace x (c (g*h) k) =
      onePlace x (act g (c h k)) + onePlace x (c g (h*k)) := by
  simpa only [map_add] using congrArg (onePlace x) (hc g h k)

include ht hc hu in
/-- The actual 2-cochain comparison for one place orbit, before
assembling the primitive over all places. All terms live in the same
idele representation via the actual one-place embeddings. -/
theorem candidate_differential (g h : Gal(L/K)) (w : Place L) :
    candidate r t c u g (h • w) + act g (candidate r t c u h w) -
      candidate r t c u (g*h) w =
        onePlace (g • (h • w)) (c g h) := by
  let Z : Place L := g • (h • w)
  let v : Place K := under w
  let T := t w
  let U := t (h • w)
  let V := t Z
  let a := residualAut t g (h • w)
  let b := residualAut t h w
  have hUV : U * b = h*T := t_residualAut t h w
  have hVA : V * a = g*U := t_residualAut t g (h • w)
  have hv : under (h • w) = v := Place.comap_smul _ _
  have ha : a • (r v).val = (r v).val := by
    have H := residualAut_fixes r t ht g (h • w)
    rw [hv] at H
    exact H
  have hb : b • (r v).val = (r v).val := residualAut_fixes r t ht h w
  have hz : V • (r v).val = Z := by
    have H := ht Z
    change V • (r (under Z)).val = Z at H
    rw [show under Z = v by exact (Place.comap_smul g _).trans hv] at H
    exact H
  have H0 := congrArg (act V) (hu v a b ha hb)
  rw [map_sub,map_add,act_act,hVA,act_onePlace,hz,sub_eq_iff_eq_add] at H0
  have hComm (x : J L) : onePlace Z (act g x) = act g (onePlace (h • w) x) :=
    (act_onePlace g (h • w) x).symm
  have H1 := c_at c hc Z g U b
  rw [hUV,hComm] at H1
  have H2 := c_at c hc Z g h T
  rw [hComm] at H2
  have H3 := c_at c hc Z V a b
  have hVComm : onePlace Z (act V (c a b)) = act V (onePlace (r v).val (c a b)) := by
    rw [act_onePlace,hz]
  rw [hVA,hVComm] at H3
  unfold candidate
  rw [hv,mul_smul,residualAut_mul]
  simp only [map_sub,map_add]
  change act V (localLift r u v a) + onePlace Z (c g U) - onePlace Z (c V a) +
      (act g (act U (localLift r u v b)) + act g (onePlace (h • w) (c h T)) -
        act g (onePlace (h • w) (c U b))) -
      (act V (localLift r u v (a*b)) + onePlace Z (c (g*h) T) - onePlace Z (c V (a*b))) = _
  rw [hVComm] at H0
  change _ = onePlace Z (c g h)
  rw [act_act g U]
  linear_combination (norm := abel) H0 + H1 - H2 - H3


private theorem onePlace_idem (w : Place L) (x : J L) :
    onePlace w (onePlace w x) = onePlace w x := by
  change Additive.ofMul (Idele.single w (Idele.single w (x.toMul w) w)) = _
  rw [Idele.single_same]
  rfl

private theorem onePlace_localLift (v : Place K) (s : Gal(L/K)) :
    onePlace (r v).val (localLift r u v s) = localLift r u v s := by
  change Additive.ofMul (Idele.single (r v).val (Idele.single (r v).val (u v s) (r v).val)) = _
  rw [Idele.single_same]
  rfl

include ht in
private theorem candidate_supported (g : Gal(L/K)) (w : Place L) :
    onePlace (g • w) (candidate r t c u g w) = candidate r t c u g w := by
  let z := g • w
  let s := residualAut t g w
  have hz := ht z
  change t z • (r (under z)).val = z at hz
  rw [show under z = under w from Place.comap_smul g w] at hz
  have he := act_onePlace (t z) (r (under w)).val (localLift r u (under w) s)
  rw [onePlace_localLift,hz] at he
  unfold candidate
  rw [map_sub,map_add,onePlace_idem,onePlace_idem,← he]

private def val (w : Place L) (x : J L) : w.Completionˣ := x.toMul w

private theorem ext_val {x y : J L} (hxy : ∀ w, val w x = val w y) : x = y :=
  Additive.toMul.injective (Idele.ext hxy)

private theorem val_onePlace (w : Place L) (x : J L) : val w (onePlace w x) = val w x := by
  change Idele.single w (x.toMul w) w = x.toMul w
  rw [Idele.single_same]

private theorem onePlace_of_val_eq {w : Place L} {x y : J L}
    (h : val w x = val w y) : onePlace w x = onePlace w y :=
  congrArg (fun a => Additive.ofMul (Idele.single w a)) h


include ht in
private theorem candidate_unit (g : Gal(L/K)) (w : Place L)
    (hU : u (under w) (residualAut t g w) ∈ (r (under w)).val.subgroup)
    (hC : ∀ a b, val (g • w) (c a b) ∈ (g • w).subgroup) :
    val (g • w) (candidate r t c u g w) ∈ (g • w).subgroup := by
  let z := g • w
  have hz := ht z
  change t z • (r (under z)).val = z at hz
  rw [show under z = under w from Place.comap_smul g w] at hz
  have hfirst : val z (act (t z) (localLift r u (under w) (residualAut t g w))) ∈ z.subgroup := by
    change ((t z) • (Idele.single (r (under w)).val (u (under w) (residualAut t g w)))) z ∈ z.subgroup
    rw [Idele.smul_single]
    generalize hu' : Place.mapUnits (Place.comap_smul_self (t z) (r (under w)).val)
        (u (under w) (residualAut t g w)) = U'
    have hU' := (Place.mapUnits_mem (Place.comap_smul_self (t z) (r (under w)).val) _).2 hU
    rw [hu'] at hU'
    have hAt : ∀ x : Place L, Idele.single (t z • (r (under w)).val) U' x ∈ x.subgroup := by
      intro x
      by_cases hx : x = t z • (r (under w)).val
      · subst x
        rw [Idele.single_same]
        exact hU'
      · rw [Idele.single_ne hx]
        exact x.subgroup.one_mem
    exact hAt z
  change val z (candidate r t c u g w) ∈ z.subgroup
  change val z (act (t z) (localLift r u (under w) (residualAut t g w))) *
      Idele.single z (val z (c g (t w))) z /
        Idele.single z (val z (c (t z) (residualAut t g w))) z ∈ z.subgroup
  rw [Idele.single_same,Idele.single_same]
  exact z.subgroup.div_mem (z.subgroup.mul_mem hfirst (hC _ _)) (hC _ _)

private def candidateAt (g : Gal(L/K)) (z : Place L) : z.Completionˣ :=
  val z (candidate r t c u g (g⁻¹ • z))

include ht in
private theorem candidateAt_eventually_unit
    (huUnit : ∀ᶠ z : Place L in cofinite, ∀ s : Gal(L/K),
      u (under z) s ∈ (r (under z)).val.subgroup) (g : Gal(L/K)) :
    ∀ᶠ z : Place L in cofinite, candidateAt r t c u g z ∈ z.subgroup := by
  have hC : ∀ᶠ z : Place L in cofinite, ∀ a b, val z (c a b) ∈ z.subgroup :=
    eventually_all.2 fun a => eventually_all.2 fun b => Idele.eventually_mem (c a b).toMul
  filter_upwards [hC,huUnit] with z hcz huz
  let w := g⁻¹ • z
  have hw : under w = under z := Place.comap_smul g⁻¹ z
  have hU : u (under w) (residualAut t g w) ∈ (r (under w)).val.subgroup := by
    rw [hw]
    exact huz _
  have hUnits : ∀ a b, val (g • w) (c a b) ∈ (g • w).subgroup := by
    change ∀ a b, val (g • (g⁻¹ • z)) (c a b) ∈ (g • (g⁻¹ • z)).subgroup
    rw [smul_inv_smul]
    exact hcz
  have he := candidate_unit r t ht c u g w hU hUnits
  change val (g • (g⁻¹ • z)) (candidate r t c u g (g⁻¹ • z)) ∈ (g • (g⁻¹ • z)).subgroup at he
  rw [smul_inv_smul] at he
  exact he

private def assemble (f : ∀ z : Place L, z.Completionˣ)
    (hf : ∀ᶠ z : Place L in cofinite, f z ∈ z.subgroup) : J L :=
  Additive.ofMul (⟨f,hf⟩ : Idele L)

private theorem val_assemble (f : ∀ z : Place L, z.Completionˣ)
    (hf : ∀ᶠ z : Place L in cofinite, f z ∈ z.subgroup) (z : Place L) :
    val z (assemble f hf) = f z := rfl

include ht in
private theorem assembly_onePlace (g : Gal(L/K))
    (hb : ∀ᶠ z : Place L in cofinite, candidateAt r t c u g z ∈ z.subgroup) (x : Place L) :
    onePlace (g • x) (assemble (candidateAt r t c u g) hb) = candidate r t c u g x := by
  rw [← candidate_supported r t ht c u g x]
  apply onePlace_of_val_eq
  rw [val_assemble]
  unfold candidateAt
  rw [inv_smul_smul]

include ht hc hu in
/-- Glue actual stabilizer primitives in the restricted product, not the
unrestricted product of completion units. The cofinite unit condition
is checked separately by taking valuations of local primitives. -/
theorem coboundary_of_local_primitives
    (huUnit : ∀ᶠ z : Place L in cofinite, ∀ s : Gal(L/K),
       u (under z) s ∈ (r (under z)).val.subgroup) :
    ∃ b : Gal(L/K) → J L, ∀ g h, b g + act g (b h) - b (g*h) = c g h := by
  let b (g : Gal(L/K)) : J L :=
    assemble (candidateAt r t c u g) (candidateAt_eventually_unit r t ht c u huUnit g)
  have hbProj (g : Gal(L/K)) (x : Place L) :
      onePlace (g • x) (b g) = candidate r t c u g x :=
    assembly_onePlace r t ht c u g _ x
  refine ⟨b,fun g h => ext_val (fun z => ?_)⟩
  let x := (g*h)⁻¹ • z
  have hz : g • (h • x) = z := by
    rw [← mul_smul]
    exact smul_inv_smul _ _
  have hδ := candidate_differential r t ht c hc u hu g h x
  rw [← hbProj g (h • x),← hbProj h x,← hbProj (g*h) x,act_onePlace g (h • x),
    show (g*h) • x = z from (mul_smul g h x).trans hz,hz] at hδ
  rw [← map_add,← map_sub] at hδ
  have h' := congrArg (val z) hδ
  rw [val_onePlace,val_onePlace] at h'
  exact h'

#print axioms candidate_differential
#print axioms coboundary_of_local_primitives

end CasselsIdeleOrbitH2Scratch
