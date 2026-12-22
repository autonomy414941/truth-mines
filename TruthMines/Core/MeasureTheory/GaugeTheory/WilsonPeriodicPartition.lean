module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPhysicalTransfer
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Periodic Wilson partition function as the true physical transfer trace
The original finite four-dimensional action splits over time slabs with
half of each spatial boundary action. Its product Haar law reindexes
exactly as the temporal-vertex/spatial-link product. This identifies the
basis-independent trace with the original periodic partition function.
-/

@[expose] public section

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

noncomputable section

private abbrev lay (T : ℕ) (S : Fin 3 → ℕ) : Fin 4 → ℕ :=
  Fin.cons T S

private instance layNeZero (T : ℕ) (S : Fin 3 → ℕ) [NeZero T]
    [∀ i, NeZero (S i)] (i : Fin 4) : NeZero (lay T S i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change NeZero T
    infer_instance
  · change NeZero (S j)
    infer_instance

private def tupleSite (T : ℕ) (S : Fin 3 → ℕ) :
    Site4D (lay T S) ≃ ZMod T × (∀ j, ZMod (S j)) :=
  (Fin.consEquiv (fun i => ZMod (lay T S i))).symm.trans <|
    (Equiv.cast (by simp [lay])).prodCongr
      (Equiv.piCongrRight fun j => Equiv.cast (by simp [lay]))

private def oneProd (X : Type*) : ZMod 1 × X ≃ X where
  toFun := Prod.snd
  invFun x := (0, x)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

private def timeSite (T : ℕ) (S : Fin 3 → ℕ) :
    Site4D (lay T S) ≃ ZMod T × Site4D (lay 1 S) :=
  (tupleSite T S).trans <|
    (Equiv.refl _).prodCongr ((tupleSite 1 S).trans (oneProd _)).symm

private def timeLink (T : ℕ) (S : Fin 3 → ℕ) :
    Link4D (lay T S) ≃ ZMod T × Link4D (lay 1 S) :=
  ((timeSite T S).prodCongr (Equiv.refl (Fin 4))).trans (Equiv.prodAssoc _ _ _)

private theorem curry_preserves {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace X] (ν : ι × κ → Measure X) [∀ p, SigmaFinite (ν p)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ X) (Measure.pi ν)
      (Measure.pi fun i => Measure.pi fun j => ν (i, j)) := by
  let e := MeasurableEquiv.curry ι κ X
  suffices h : MeasurePreserving e.symm (Measure.pi fun i => Measure.pi fun j => ν (i, j))
      (Measure.pi ν) from h.symm
  refine ⟨e.symm.measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro sets hsets
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi Set.countable_univ (fun i _ => hsets i))]
  have hpre : e.symm ⁻¹' (Set.pi Set.univ sets) =
      Set.pi Set.univ (fun i => Set.pi Set.univ fun j => sets (i, j)) := by
    ext f
    simp [e, MeasurableEquiv.coe_curry_symm, Function.uncurry]
  rw [hpre]
  simp only [Measure.pi_pi, Fintype.prod_prod_type]

private def timeLayer (N T : ℕ) (S : Fin 3 → ℕ) :
    (Link4D (lay T S) → SUN N) ≃ᵐ (ZMod T → Link4D (lay 1 S) → SUN N) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ZMod T × Link4D (lay 1 S) => SUN N)
    (timeLink T S)).trans (MeasurableEquiv.curry _ _ _)

private theorem timeSite_fst (T : ℕ) (S : Fin 3 → ℕ) (u : Site4D (lay T S)) :
    (timeSite T S u).1 = u 0 := rfl

private theorem timeSite_succ (T : ℕ) (S : Fin 3 → ℕ)
    (u : Site4D (lay T S)) (j : Fin 3) :
    (timeSite T S u).2 j.succ = u j.succ := by
  simp [timeSite, tupleSite, oneProd, Fin.consEquiv, Equiv.cast_apply]
  rfl

private theorem temporalShift_reindexes (T : ℕ) (S : Fin 3 → ℕ) (u : Site4D (lay T S)) :
    timeSite T S (shiftSite u 0) = ((timeSite T S u).1 + 1, (timeSite T S u).2) := by
  apply Prod.ext
  · simp [timeSite_fst, shiftSite]
    rfl
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((timeSite T S (shiftSite u 0)).2 0 : ZMod 1) = (timeSite T S u).2 0
      exact @Subsingleton.elim (ZMod 1) inferInstance _ _
    · simp [timeSite_succ, shiftSite, Function.update_of_ne, Fin.succ_ne_zero]
      rfl

private theorem spatialShift_reindexes (T : ℕ) (S : Fin 3 → ℕ)
    (u : Site4D (lay T S)) (j : Fin 3) :
    timeSite T S (shiftSite u j.succ) =
      ((timeSite T S u).1, shiftSite (timeSite T S u).2 j.succ) := by
  apply Prod.ext
  · simp [timeSite_fst, shiftSite, Function.update_of_ne, (Fin.succ_ne_zero j).symm]
    rfl
  · funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · change ((timeSite T S (shiftSite u j.succ)).2 0 : ZMod 1) =
          shiftSite (timeSite T S u).2 j.succ 0
      exact @Subsingleton.elim (ZMod 1) inferInstance _ _
    · by_cases h : k = j
      · subst k
        simp [timeSite_succ, shiftSite]
        rfl
      · have hk : k.succ ≠ j.succ := fun he => h (Fin.succ_inj.mp he)
        simp [timeSite_succ, shiftSite, Function.update_of_ne, hk]
        rfl


private theorem layerValue_reindexes {N T : ℕ} {S : Fin 3 → ℕ}
    (U : GaugeConfig N (lay T S)) (u : Site4D (lay T S)) (d : Fin 4) :
    U (u, d) =
      timeLayer N T S U (timeSite T S u).1 ((timeSite T S u).2, d) := by
  change U (u, d) = U ((timeSite T S).symm (timeSite T S u), d)
  rw [Equiv.symm_apply_apply]

private theorem actualTemporalPlaquette_reindexes {N T : ℕ} {S : Fin 3 → ℕ}
    (U : GaugeConfig N (lay T S)) (u : Site4D (lay T S)) (j : Fin 3) :
    let t := (timeSite T S u).1
    let x := (timeSite T S u).2
    let V := timeLayer N T S U
    plaquetteHolonomy U ⟨(u, 0, j.succ), Fin.succ_pos j⟩ =
      V t (x, 0) * V (t + 1) (x, j.succ) *
        (V t (shiftSite x j.succ, 0))⁻¹ * (V t (x, j.succ))⁻¹ := by
  unfold plaquetteHolonomy
  rw [layerValue_reindexes U u 0,
    layerValue_reindexes U (shiftSite u 0) j.succ,
    layerValue_reindexes U (shiftSite u j.succ) 0,
    layerValue_reindexes U u j.succ, temporalShift_reindexes,
    spatialShift_reindexes]

private theorem actualSpatialPlaquette_reindexes {N T : ℕ} {S : Fin 3 → ℕ}
    (U : GaugeConfig N (lay T S)) (u : Site4D (lay T S)) {i j : Fin 3} (h : i < j) :
    let t := (timeSite T S u).1
    let x := (timeSite T S u).2
    plaquetteHolonomy U ⟨(u, i.succ, j.succ), Fin.succ_lt_succ_iff.mpr h⟩ =
      plaquetteHolonomy (timeLayer N T S U t) ⟨(x, i.succ, j.succ), Fin.succ_lt_succ_iff.mpr h⟩ := by
  unfold plaquetteHolonomy
  rw [layerValue_reindexes U u i.succ,
    layerValue_reindexes U (shiftSite u i.succ) j.succ,
    layerValue_reindexes U (shiftSite u j.succ) i.succ,
    layerValue_reindexes U u j.succ, spatialShift_reindexes, spatialShift_reindexes]


private def timePlaquette (T : ℕ) (S : Fin 3 → ℕ) :
    Plaquette4D (lay T S) ≃ ZMod T × Plaquette4D (lay 1 S) where
  toFun p := ((timeSite T S p.1.1).1, ⟨((timeSite T S p.1.1).2, p.1.2), p.2⟩)
  invFun q := ⟨((timeSite T S).symm (q.1, q.2.1.1), q.2.1.2), q.2.2⟩
  left_inv p := by
    rcases p with ⟨⟨x, i, j⟩, h⟩
    apply Subtype.ext
    change ((timeSite T S).symm (timeSite T S x), i, j) = (x, i, j)
    rw [Equiv.symm_apply_apply]
  right_inv q := by
    rcases q with ⟨t, ⟨⟨x, i, j⟩, h⟩⟩
    apply Prod.ext
    · change (timeSite T S ((timeSite T S).symm (t, x))).1 = t
      rw [Equiv.apply_symm_apply]
    · apply Subtype.ext
      change ((timeSite T S ((timeSite T S).symm (t, x))).2, i, j) = (x, i, j)
      rw [Equiv.apply_symm_apply]

private def timeLayerAction {N T : ℕ} {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]
    (β : ℝ) (U : GaugeConfig N (lay T S)) (t : ZMod T) : ℝ :=
  β * ∑ p : Plaquette4D (lay 1 S),
    (1 - (plaquetteHolonomy U ((timePlaquette T S).symm (t, p))).1.trace.re / (N : ℝ))

private theorem actualActionByLayers {N T : ℕ} {S : Fin 3 → ℕ} [NeZero T]
    [∀ j, NeZero (S j)] (β : ℝ) (U : GaugeConfig N (lay T S)) :
    wilsonAction β U = ∑ t : ZMod T, timeLayerAction β U t := by
  unfold wilsonAction timeLayerAction
  rw [← Finset.mul_sum]
  let f : Plaquette4D (lay T S) → ℝ :=
    fun p => 1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)
  let e := timePlaquette T S
  refine congrArg (β * ·) ?_
  calc
    (∑ p, f p) = ∑ q : ZMod T × Plaquette4D (lay 1 S), f (e.symm q) :=
      Fintype.sum_equiv e f (fun q => f (e.symm q)) fun p => by
        rw [Equiv.symm_apply_apply]
    _ = ∑ t : ZMod T, ∑ p : Plaquette4D (lay 1 S), f (e.symm (t, p)) :=
      Fintype.sum_prod_type (fun q => f (e.symm q))

private theorem actualWeightByLayers {N T : ℕ} {S : Fin 3 → ℕ} [NeZero T]
    [∀ j, NeZero (S j)] (β : ℝ) (U : GaugeConfig N (lay T S)) :
    boltzmannWeight β U = ∏ t : ZMod T, Real.exp (-timeLayerAction β U t) := by
  unfold boltzmannWeight
  rw [actualActionByLayers, ← Finset.sum_neg_distrib, Real.exp_sum]


private def temporalLabel (S : Fin 3 → ℕ) :
    {p : Plaquette4D (lay 1 S) // p.1.2.1 = 0} ≃ Site4D (lay 1 S) × Fin 3 where
  toFun p := (p.1.1.1, Fin.predAbove 0 p.1.1.2.2)
  invFun q := ⟨⟨(q.1, 0, q.2.succ), Fin.succ_pos _⟩, rfl⟩
  left_inv p := by
    rcases p with ⟨⟨⟨x, i, j⟩, hij⟩, hi⟩
    change i = 0 at hi
    subst i
    apply Subtype.ext
    apply Subtype.ext
    change (x, (0 : Fin 4), (Fin.predAbove (0 : Fin 3) j).succ) = (x, 0, j)
    rw [Fin.succ_predAbove_zero (ne_of_gt hij)]
  right_inv q := by
    exact Prod.ext rfl Fin.predAbove_zero_succ

private def temporalSlabDefect {N : ℕ} {S : Fin 3 → ℕ}
    (V V' : GaugeConfig N (lay 1 S)) (W : Site4D (lay 1 S) → SUN N)
    (q : Site4D (lay 1 S) × Fin 3) : ℝ :=
  1 - ((W q.1 * V' (q.1, q.2.succ) * (W (shiftSite q.1 q.2.succ))⁻¹ *
      (V (q.1, q.2.succ))⁻¹).1.trace.re) / (N : ℝ)

private def temporalSlabAction {N : ℕ} {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]
    (β : ℝ) (V V' : GaugeConfig N (lay 1 S)) (W : Site4D (lay 1 S) → SUN N) : ℝ :=
  β * ∑ q : Site4D (lay 1 S) × Fin 3, temporalSlabDefect V V' W q

private theorem actualLayerAction_twoParts {N T : ℕ} {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]
    (β : ℝ) (U : GaugeConfig N (lay T S)) (t : ZMod T) :
    let V := timeLayer N T S U
    timeLayerAction (N := N) (T := T) (S := S) β U t =
      temporalSlabAction (N := N) (S := S) β (V t) (V (t + 1)) (fun x => V t (x, 0)) +
        spatialActionOnSlice (N := N) (S := S) β (V t) := by
  classical
  dsimp only
  let f : Plaquette4D (lay 1 S) → ℝ := fun p =>
    1 - (plaquetteHolonomy U ((timePlaquette T S).symm (t, p))).1.trace.re / (N : ℝ)
  let isTime : Plaquette4D (lay 1 S) → Prop := fun p => p.1.2.1 = 0
  let g : Site4D (lay 1 S) × Fin 3 → ℝ :=
    temporalSlabDefect (N := N) (S := S) (timeLayer N T S U t)
      (timeLayer N T S U (t + 1)) (fun x => timeLayer N T S U t (x, 0))
  let h : {p // ¬ isTime p} → ℝ := fun p =>
    1 - (plaquetteHolonomy (timeLayer N T S U t) p.1).1.trace.re / (N : ℝ)
  have hsum : (∑ p, f p) = (∑ p : {p // isTime p}, f p.1) +
      (∑ p : {p // ¬ isTime p}, f p.1) := by
    calc
      (∑ p, f p) = ∑ q, f (Equiv.sumCompl isTime q) :=
        ((Equiv.sumCompl isTime).sum_comp f).symm
      _ = _ := Fintype.sum_sum_type (fun q => f (Equiv.sumCompl isTime q))
  have hTemporal : (∑ p : {p // isTime p}, f p.1) = ∑ q, g q := by
    refine Fintype.sum_equiv (temporalLabel S) (fun p => f p.1) g ?_
    intro p
    obtain ⟨⟨x, j⟩, rfl⟩ := (temporalLabel S).symm.surjective p
    rw [(temporalLabel S).apply_symm_apply]
    let u := (timeSite T S).symm (t, x)
    change 1 - (plaquetteHolonomy U ⟨(u, 0, j.succ), Fin.succ_pos j⟩).1.trace.re / (N : ℝ) = g (x, j)
    rw [actualTemporalPlaquette_reindexes]
    have hx : timeSite T S u = (t, x) := Equiv.apply_symm_apply _ _
    simp only [hx]
    rfl
  have hSpatial : (∑ p : {p // ¬ isTime p}, f p.1) = ∑ p, h p := by
    refine Finset.sum_congr rfl ?_
    rintro ⟨⟨⟨x, i, j⟩, hij⟩, hi⟩ _
    change i ≠ 0 at hi
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_trans (Fin.succ_pos i) hij))
    let u := (timeSite T S).symm (t, x)
    change 1 - (plaquetteHolonomy U ⟨(u, i.succ, j.succ), hij⟩).1.trace.re / (N : ℝ) = _
    rw [actualSpatialPlaquette_reindexes U u (Fin.succ_lt_succ_iff.mp hij)]
    have hx : timeSite T S u = (t, x) := Equiv.apply_symm_apply _ _
    simp only [hx]
    rfl
  change β * (∑ p, f p) = β * (∑ q, g q) + β * (∑ p, h p)
  rw [hsum, hTemporal, hSpatial, mul_add]


private theorem actualWeight_symmetricSlabs {N T : ℕ} {S : Fin 3 → ℕ} [NeZero T]
    [∀ j, NeZero (S j)] (β : ℝ) (U : GaugeConfig N (lay T S)) :
    let V := timeLayer N T S U
    boltzmannWeight β U = ∏ t : ZMod T, Real.exp (-
      (temporalSlabAction (N := N) (S := S) β (V t) (V (t + 1)) (fun x => V t (x, 0)) +
        spatialActionOnSlice (N := N) (S := S) β (V t) / 2 +
        spatialActionOnSlice (N := N) (S := S) β (V (t + 1)) / 2)) := by
  let V := timeLayer N T S U
  let f : ZMod T → ℝ := fun t =>
    temporalSlabAction (N := N) (S := S) β (V t) (V (t + 1)) (fun x => V t (x, 0))
  let g : ZMod T → ℝ := fun t => spatialActionOnSlice (N := N) (S := S) β (V t)
  have hLayer (t : ZMod T) : timeLayerAction β U t = f t + g t :=
    actualLayerAction_twoParts β U t
  have hShift : (∑ t : ZMod T, g (t + 1)) = ∑ t : ZMod T, g t :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod T)) g
  change boltzmannWeight β U = ∏ t : ZMod T, Real.exp (-(f t + g t / 2 + g (t + 1) / 2))
  rw [actualWeightByLayers]
  simp_rw [hLayer]
  rw [← Real.exp_sum, ← Real.exp_sum]
  apply congrArg Real.exp
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_div, hShift]
  ring


private def temporalLinkSite (S : Fin 3 → ℕ) :
    {e : Link4D (lay 1 S) // e.2 = 0} ≃ Site4D (lay 1 S) where
  toFun e := e.1.1
  invFun x := ⟨(x, 0), rfl⟩
  left_inv e := Subtype.ext (Prod.ext rfl e.2.symm)
  right_inv _ := rfl

private def blockLink (T : ℕ) (S : Fin 3 → ℕ) :
    Link4D (lay T S) ≃
      (ZMod T × Site4D (lay 1 S)) ⊕ (ZMod T × SliceLink S) :=
  (timeLink T S).trans <|
    ((Equiv.refl (ZMod T)).prodCongr (Equiv.sumCompl (fun e : Link4D (lay 1 S) => e.2 = 0)).symm).trans <|
      (Equiv.prodSumDistrib _ _ _).trans <|
        ((Equiv.refl (ZMod T)).prodCongr (temporalLinkSite S)).sumCongr (Equiv.refl _)

private def blockField (N T : ℕ) (S : Fin 3 → ℕ) :
    GaugeConfig N (lay T S) ≃ᵐ
      (ZMod T → Site4D (lay 1 S) → SUN N) × (ZMod T → SliceSpace S N) :=
  (MeasurableEquiv.piCongrLeft _ (blockLink T S)).trans <|
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => SUN N)).trans <|
      (MeasurableEquiv.curry _ _ _).prodCongr (MeasurableEquiv.curry _ _ _)

private theorem existingProductHaar_reindexes_time_space {N T : ℕ} {S : Fin 3 → ℕ} [NeZero T]
    [∀ i, NeZero (S i)] :
    MeasurePreserving (blockField N T S) (configHaar N (lay T S))
      ((Measure.pi fun _ : ZMod T => Measure.pi fun _ : Site4D (lay 1 S) => sunHaar N).prod
        (Measure.pi fun _ : ZMod T => Measure.pi fun _ : SliceLink S => sunHaar N)) := by
  unfold blockField
  have h₁ := measurePreserving_piCongrLeft (fun _ => sunHaar N) (blockLink T S)
  have h₂ := measurePreserving_sumPiEquivProdPi
    (fun _ : (ZMod T × Site4D (lay 1 S)) ⊕ (ZMod T × SliceLink S) => sunHaar N)
  have h₃ := MeasurePreserving.prod
    (curry_preserves fun _ : ZMod T × Site4D (lay 1 S) => sunHaar N)
    (curry_preserves fun _ : ZMod T × SliceLink S => sunHaar N)
  exact (h₃.comp h₂).comp h₁


private theorem blockLink_temporal (T : ℕ) (S : Fin 3 → ℕ) (t : ZMod T)
    (x : Site4D (lay 1 S)) :
    blockLink T S ((timeLink T S).symm (t, (x, 0))) = Sum.inl (t, x) := by
  simp only [blockLink, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply]
  rw [Equiv.sumCompl_symm_apply_of_pos (p := fun e : Link4D (lay 1 S) => e.2 = 0)
    (a := (x, 0)) rfl]
  rfl

private theorem blockLink_spatial (T : ℕ) (S : Fin 3 → ℕ) (t : ZMod T)
    (p : SliceLink S) :
    blockLink T S ((timeLink T S).symm (t, p.1)) = Sum.inr (t, p) := by
  simp only [blockLink, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply]
  rw [Equiv.sumCompl_symm_apply_of_neg (p := fun e : Link4D (lay 1 S) => e.2 = 0)
    (a := p.1) p.2]
  rfl

private theorem constPiCongrApply {α δ X : Type*} [MeasurableSpace X]
    (e : α ≃ δ) (U : α → X) (q : δ) :
    MeasurableEquiv.piCongrLeft (fun _ => X) e U q = U (e.symm q) := by
  simpa only [Equiv.apply_symm_apply] using
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : δ => X) e U (e.symm q)

private theorem existingTemporalFieldProjection {N T : ℕ} {S : Fin 3 → ℕ}
    (U : GaugeConfig N (lay T S)) (t : ZMod T) (x : Site4D (lay 1 S)) :
    (blockField N T S U).1 t x = timeLayer N T S U t (x, 0) := by
  change MeasurableEquiv.piCongrLeft (fun _ => SUN N) (blockLink T S) U (Sum.inl (t, x)) =
    MeasurableEquiv.piCongrLeft (fun _ => SUN N) (timeLink T S) U (t, x, 0)
  simp only [constPiCongrApply, ← blockLink_temporal T S t x, Equiv.symm_apply_apply]

private theorem existingSpatialFieldProjection {N T : ℕ} {S : Fin 3 → ℕ}
    (U : GaugeConfig N (lay T S)) (t : ZMod T) (p : SliceLink S) :
    (blockField N T S U).2 t p = timeLayer N T S U t p.1 := by
  change MeasurableEquiv.piCongrLeft (fun _ => SUN N) (blockLink T S) U (Sum.inr (t, p)) =
    MeasurableEquiv.piCongrLeft (fun _ => SUN N) (timeLink T S) U (t, p.1)
  simp only [constPiCongrApply, ← blockLink_spatial T S t p, Equiv.symm_apply_apply]


private theorem temporalSlabAction_congr {N : ℕ} {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]
    (β : ℝ) (V V' Y Y' : GaugeConfig N (lay 1 S)) (W : Site4D (lay 1 S) → SUN N)
    (hV : ∀ e, e.2 ≠ 0 → V e = V' e) (hY : ∀ e, e.2 ≠ 0 → Y e = Y' e) :
    temporalSlabAction β V Y W = temporalSlabAction β V' Y' W := by
  unfold temporalSlabAction temporalSlabDefect
  refine congrArg (β * ·) (Finset.sum_congr rfl ?_)
  rintro ⟨x, j⟩ _
  rw [hV (x, j.succ) (Fin.succ_ne_zero _), hY (x, j.succ) (Fin.succ_ne_zero _)]

private def spatialTimeOrder (S : Fin 3 → ℕ) : Site4D (sliceLengths S) × Fin 3 ≃ SliceLink S where
  toFun q := ⟨(q.1, q.2.succ), Fin.succ_ne_zero _⟩
  invFun q := (q.1.1, Fin.predAbove 0 q.1.2)
  left_inv _q := Prod.ext rfl Fin.predAbove_zero_succ
  right_inv q := Subtype.ext (Prod.ext rfl (Fin.succ_predAbove_zero q.2))

private theorem slab_eq_temporalSlab {N : ℕ} {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]
    (β : ℝ) (V V' : SliceSpace S N) (W : Site4D (sliceLengths S) → SUN N) :
    slabWilsonWeight β V V' W = Real.exp (-(temporalSlabAction β (sliceLift V) (sliceLift V') W +
      spatialActionOnSlice β (sliceLift V) / 2 + spatialActionOnSlice β (sliceLift V') / 2)) := by
  rw [slabWilsonWeight_formula]
  have h : (∑ q : SliceLink S,
      (1 - ((W q.1.1 * V' q * (W (shiftSite q.1.1 q.1.2))⁻¹ * (V q)⁻¹).1.trace).re / (N : ℝ))) =
      ∑ q : Site4D (sliceLengths S) × Fin 3,
      (1 - ((W q.1 * sliceLift V' (q.1, q.2.succ) * (W (shiftSite q.1 q.2.succ))⁻¹ *
        (sliceLift V (q.1, q.2.succ))⁻¹).1.trace).re / (N : ℝ)) := by
    rw [← (spatialTimeOrder S).sum_comp]
    apply Finset.sum_congr rfl
    intro q _
    simp only [spatialTimeOrder, Equiv.coe_fn_mk, sliceLift, dite_eq_left (Fin.succ_ne_zero _)]
  unfold temporalSlabAction temporalSlabDefect
  rw [h]

private theorem actualWeight_separated {N T : ℕ} {S : Fin 3 → ℕ} [NeZero T] [∀ j, NeZero (S j)]
    (β : ℝ) (U : GaugeConfig N (lay T S)) :
    let B := blockField N T S U
    boltzmannWeight β U = ∏ t : ZMod T, slabWilsonWeight β (B.2 t) (B.2 (t + 1)) (B.1 t) := by
  dsimp only
  rw [actualWeight_symmetricSlabs]
  refine Finset.prod_congr rfl ?_
  intro t _
  have hAt (τ : ZMod T) (e : Link4D (lay 1 S)) (he : e.2 ≠ 0) :
      timeLayer N T S U τ e = sliceLift ((blockField N T S U).2 τ) e := by
    simpa only [sliceLift, dite_eq_left he] using
      (existingSpatialFieldProjection U τ ⟨e, he⟩).symm
  have hW : (fun x => timeLayer N T S U t (x, 0)) = (blockField N T S U).1 t :=
    funext fun x => (existingTemporalFieldProjection U t x).symm
  rw [slab_eq_temporalSlab]
  rw [hW, temporalSlabAction_congr β _ _ _ _ _ (hAt t) (hAt (t + 1)),
    spatialActionOnSlice_congr β _ _ (hAt t),
    spatialActionOnSlice_congr β _ _ (hAt (t + 1))]


private theorem actualWilsonPartition_cyclicProjectedKernel {N T : ℕ} {S : Fin 3 → ℕ}
    [NeZero T] [∀ j, NeZero (S j)] (β : ℝ) :
    partitionFunction N (lay T S) β =
      ∫ V : ZMod T → SliceSpace S N,
        ∏ t : ZMod T, (∫ W : SliceGaugeGroup (S := S) (N := N), slabWilsonWeight β (V t) (V (t + 1)) W ∂(vertexHaar S N))
        ∂(Measure.pi fun _ : ZMod T => Measure.pi fun _ : SliceLink S => sunHaar N) := by
  let Wt := ZMod T → Site4D (lay 1 S) → SUN N
  let Vt := ZMod T → SliceSpace S N
  let μW : Measure Wt := Measure.pi fun _ : ZMod T => Measure.pi fun _ : Site4D (lay 1 S) => sunHaar N
  let μV : Measure Vt := Measure.pi fun _ : ZMod T => Measure.pi fun _ : SliceLink S => sunHaar N
  let H : Wt × Vt → ℝ := fun z =>
    ∏ t : ZMod T, slabWilsonWeight β (z.2 t) (z.2 (t + 1)) (z.1 t)
  have hPres : MeasurePreserving (blockField N T S) (configHaar N (lay T S)) (μW.prod μV) :=
    existingProductHaar_reindexes_time_space
  have hExact : H ∘ blockField N T S = boltzmannWeight (N := N) (L := lay T S) β :=
    funext fun U => (actualWeight_separated β U).symm
  have hInt : Integrable H (μW.prod μV) := by
    apply (hPres.integrable_comp_emb (blockField N T S).measurableEmbedding).mp
    rw [hExact]
    exact (continuous_boltzmannWeight (N := N) (L := lay T S) β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold partitionFunction
  calc
    ∫ U, boltzmannWeight β U ∂(configHaar N (lay T S)) =
        ∫ U, H (blockField N T S U) ∂(configHaar N (lay T S)) := by
      exact integral_congr_ae (Filter.Eventually.of_forall (actualWeight_separated β))
    _ = ∫ z, H z ∂(μW.prod μV) := hPres.integral_comp' H
    _ = ∫ V, ∫ W, H (W, V) ∂μW ∂μV := integral_prod_symm H hInt
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro V
      exact integral_fintype_prod_eq_prod (fun t W => slabWilsonWeight β (V t) (V (t + 1)) W)


private theorem partitionFunction_hasSum_consExtent
    {N T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {β : ℝ} (hβ : 0 ≤ β)
    {ι : Type*} (e : HilbertBasis ι ℂ (gaugeFixed (S := S) (N := N))) :
    HasSum (fun j => ⟪e j, (spatialPhysicalWilsonTransfer β ^ T) (e j)⟫_ℂ)
      (@partitionFunction N (Fin.cons T S) (layNeZero T S) β : ℂ) := by
  cases T with
  | zero => exact ((NeZero.ne 0) rfl).elim
  | succ n =>
    have ht := spatialPhysicalWilsonTransfer_hasSum_periodicKernel hβ n e
    have hc := congrArg Complex.ofReal (actualWilsonPartition_cyclicProjectedKernel
      (N := N) (T := n + 1) (S := S) β)
    have hd : (@partitionFunction N (Fin.cons (n + 1) S) (layNeZero (n + 1) S) β : ℂ) =
        ∫ V : ZMod (n + 1) → SliceSpace S N, ∏ t : ZMod (n + 1),
          (∫ W : SliceGaugeGroup (S := S) (N := N),
            (slabWilsonWeight β (V t) (V (t + 1)) W : ℂ) ∂(vertexHaar S N))
          ∂(Measure.pi fun _ : ZMod (n + 1) => sunProductHaar N (SliceLink S)) := by
      rw [hc, ← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
      simp only [Complex.ofReal_prod, integral_complex_ofReal]
    exact hd.symm ▸ ht


private theorem partitionFunction_congr {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ i, NeZero (L₁ i)] [∀ i, NeZero (L₂ i)] (h : L₁ = L₂) (β : ℝ) :
    partitionFunction N L₁ β = partitionFunction N L₂ β := by
  subst L₂
  rfl

/-- The genuine finite periodic Wilson partition function equals the trace
of the corresponding power of the finite physical transfer. The trace is
expressed as its summable diagonal for every Hilbert basis; the original
temporal links, including their wrap-around, remain Haar integrated. -/
theorem partitionFunction_hasSum_physicalWilsonTransfer
    {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] {β : ℝ} (hβ : 0 ≤ β)
    {ι : Type*} (e : HilbertBasis ι ℂ
      (gaugeFixed (S := fun j : Fin 3 => L j.succ) (N := N))) :
    HasSum (fun j => ⟪e j, (spatialPhysicalWilsonTransfer β ^ L 0) (e j)⟫_ℂ)
      (partitionFunction N L β : ℂ) := by
  let S : Fin 3 → ℕ := fun j => L j.succ
  have hL : (Fin.cons (L 0) S : Fin 4 → ℕ) = L := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Fin.cons_zero _ _
    · exact Fin.cons_succ _ _ _
  have hZ := partitionFunction_congr (N := N) hL β
  have h := partitionFunction_hasSum_consExtent (T := L 0) (S := S) hβ e
  exact (congrArg Complex.ofReal hZ) ▸ h

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
