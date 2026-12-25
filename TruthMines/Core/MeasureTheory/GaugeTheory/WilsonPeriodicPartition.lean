module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSliceObservables
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTemporalPlaquette
import Mathlib.MeasureTheory.Integral.Pi
import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.ProductChart

/-!
# Physical transfer traces for the periodic Wilson partition and spatial correlations
The original finite four-dimensional action splits over time slabs with
half of each spatial boundary action. Its product Haar law reindexes
exactly as the temporal-vertex/spatial-link product. This identifies the
basis-independent trace with the original periodic partition function.
For inserted continuous spatial observables the same normalized
correlation has both the kernel-oriented and the source-oriented trace
formulas, related by adjoints and conjugation.
-/

@[expose] public section

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

noncomputable section

private abbrev lay (T : ℕ) (S : Fin 3 → ℕ) : Fin 4 → ℕ :=
  Fin.cons T S

scoped instance instNeZeroConsExtent (T : ℕ) (S : Fin 3 → ℕ) [NeZero T]
    [∀ i, NeZero (S i)] (i : Fin 4) : NeZero ((Fin.cons T S : Fin 4 → ℕ) i) := by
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
    (measurePreserving_curry_pi fun _ : ZMod T × Site4D (lay 1 S) => sunHaar N)
    (measurePreserving_curry_pi fun _ : ZMod T × SliceLink S => sunHaar N)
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


/-- Restrict an original periodic link field to its spatial links on the
given time slice. The incoming configuration and the slice Haar coordinates
are the actual Wilson lattices, not new configuration types. -/
def spatialSliceAt {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (t : ZMod (L 0)) :
    SliceSpace (fun j : Fin 3 => L j.succ) N :=
  fun p => U (Fin.cons (α := fun i : Fin 4 => ZMod (L i)) t (fun j => p.1.1 j.succ), p.1.2)

theorem continuous_spatialSliceAt {N : ℕ} {L : Fin 4 → ℕ} (t : ZMod (L 0)) :
    Continuous (fun U : GaugeConfig N L => spatialSliceAt U t) :=
  continuous_pi fun _ => continuous_apply _

private theorem timeSite_insertTime {T : ℕ} {S : Fin 3 → ℕ} (t : ZMod T)
    (x : Site4D (lay 1 S)) :
    timeSite T S (Fin.cons t (fun j => x j.succ)) = (t, x) := by
  apply Prod.ext
  · rw [timeSite_fst]
    rfl
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact @Subsingleton.elim (ZMod 1) inferInstance _ _
    · rw [timeSite_succ]
      rfl

private theorem spatialSliceAt_lay {N T : ℕ} {S : Fin 3 → ℕ} (U : GaugeConfig N (lay T S))
    (t : ZMod T) :
    spatialSliceAt U t = (blockField N T S U).2 t := by
  funext p
  let q : SliceLink S := p
  let u : Site4D (lay T S) := Fin.cons t (fun j => q.1.1 j.succ)
  have hx : timeSite T S u = (t, q.1.1) := timeSite_insertTime t q.1.1
  have hLink : timeLink T S (u, q.1.2) = (t, q.1) := by
    change ((timeSite T S u).1, (timeSite T S u).2, q.1.2) = (t, q.1)
    rw [hx]
  change U (u, q.1.2) = (blockField N T S U).2 t q
  rw [existingSpatialFieldProjection (N := N) (T := T) (S := S) U t q]
  change U (u, q.1.2) =
    (MeasurableEquiv.piCongrLeft (fun _ => SUN N) (timeLink T S) U) (t, q.1)
  rw [constPiCongrApply, ← hLink, Equiv.symm_apply_apply]

/-- The product of the prescribed spatial observables on the original
periodic configuration, with unobserved slices assigned the unit. -/
def spatialWilsonPeriodicObservable {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (F : ZMod (L 0) → C(SliceSpace (fun j : Fin 3 => L j.succ) N, ℂ)) :
    GaugeConfig N L → ℂ :=
  fun U => ∏ t : ZMod (L 0), F t (spatialSliceAt U t)

/-- The original temporal links on a given periodic slice, indexed by
the vertices of the existing spatial slice. -/
def temporalVertexFieldAt {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (t : ZMod (L 0)) :
    Site4D (sliceLengths (fun j : Fin 3 => L j.succ)) → SUN N :=
  fun x => U (Fin.cons (α := fun i : Fin 4 => ZMod (L i)) t (fun j => x j.succ), 0)

theorem continuous_temporalVertexFieldAt {N : ℕ} {L : Fin 4 → ℕ} (t : ZMod (L 0)) :
    Continuous (fun U : GaugeConfig N L => temporalVertexFieldAt U t) :=
  continuous_pi fun _ => continuous_apply _

private theorem temporalVertexFieldAt_lay {N T : ℕ} {S : Fin 3 → ℕ}
    (U : GaugeConfig N (lay T S)) (t : ZMod T) :
    temporalVertexFieldAt U t = (blockField N T S U).1 t := by
  funext x
  let y : Site4D (lay 1 S) := x
  let u : Site4D (lay T S) := Fin.cons t (fun j => y j.succ)
  have hx : timeSite T S u = (t, y) := timeSite_insertTime t y
  have hLink : timeLink T S (u, 0) = (t, y, 0) :=
    congrArg (fun z : ZMod T × Site4D (lay 1 S) => (z.1, z.2, (0 : Fin 4))) hx
  change U (u, 0) = (blockField N T S U).1 t y
  rw [existingTemporalFieldProjection (N := N) (T := T) (S := S) U t y]
  change U (u, 0) =
    (MeasurableEquiv.piCongrLeft (fun _ => SUN N) (timeLink T S) U) (t, y, 0)
  rw [constPiCongrApply, ← hLink, Equiv.symm_apply_apply]

/-- The actual period-`T` Wilson configuration, reorganized into its
time-indexed temporal links and spatial slice fields. -/
@[no_expose] def originalTemporalSpatialEquiv (N T : ℕ) (S : Fin 3 → ℕ) :
    GaugeConfig N (Fin.cons T S) ≃ᵐ
      (ZMod T → SliceGaugeGroup (S := S) (N := N)) × (ZMod T → SliceSpace S N) :=
  blockField N T S

theorem originalTemporalSpatialEquiv_apply {N T : ℕ} {S : Fin 3 → ℕ}
    (U : GaugeConfig N (Fin.cons T S)) :
    originalTemporalSpatialEquiv N T S U =
      ((fun t => temporalVertexFieldAt U t), (fun t => spatialSliceAt U t)) := by
  unfold originalTemporalSpatialEquiv
  exact Prod.ext (funext fun t => (temporalVertexFieldAt_lay U t).symm)
    (funext fun t => (spatialSliceAt_lay U t).symm)

theorem measurePreserving_originalTemporalSpatialEquiv {N T : ℕ} {S : Fin 3 → ℕ}
    [NeZero T] [∀ j, NeZero (S j)] [∀ i, NeZero ((Fin.cons T S : Fin 4 → ℕ) i)] :
    MeasurePreserving (originalTemporalSpatialEquiv N T S) (configHaar N (Fin.cons T S))
      ((Measure.pi fun _ : ZMod T => vertexHaar S N).prod
        (Measure.pi fun _ : ZMod T => sunProductHaar N (SliceLink S))) := by
  unfold originalTemporalSpatialEquiv
  exact existingProductHaar_reindexes_time_space

/-- The unmodified Wilson weight is the exact product over the
original spatial slices and oriented temporal vertex links. -/
theorem boltzmannWeight_eq_temporalSpatial_product {N T : ℕ} {S : Fin 3 → ℕ}
    [NeZero T] [∀ j, NeZero (S j)] [∀ i, NeZero ((Fin.cons T S : Fin 4 → ℕ) i)]
    (β : ℝ) (U : GaugeConfig N (Fin.cons T S)) :
    boltzmannWeight β U = ∏ t : ZMod T,
      slabWilsonWeight (S := S) β (spatialSliceAt U t) (spatialSliceAt U (t+1 : ZMod T))
        (temporalVertexFieldAt U t) := by
  simpa only [spatialSliceAt_lay, temporalVertexFieldAt_lay] using actualWeight_separated β U

/-- The original configuration observable with the outgoing spatial
field transported by the actual temporal links on every periodic slab. -/
def wilsonPeriodicSlabObservable {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (Q : ZMod (L 0) → C(SliceSpace (fun j : Fin 3 => L j.succ) N ×
                           SliceSpace (fun j : Fin 3 => L j.succ) N, ℂ)) :
    GaugeConfig N L → ℂ :=
  fun U => ∏ t : ZMod (L 0), Q t
    (spatialSliceAt U t, sliceGauge (temporalVertexFieldAt U t) (spatialSliceAt U (t + 1)))

private theorem continuous_wilsonPeriodicSlabObservable {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (Q : ZMod (L 0) → C(SliceSpace (fun j : Fin 3 => L j.succ) N ×
                           SliceSpace (fun j : Fin 3 => L j.succ) N, ℂ)) :
    Continuous (wilsonPeriodicSlabObservable Q) :=
  continuous_finsetProd _ fun t _ => (Q t).continuous.comp
    ((continuous_spatialSliceAt t).prodMk
      (continuous_sliceGauge_pair.comp ((continuous_temporalVertexFieldAt t).prodMk
        (continuous_spatialSliceAt (t + 1)))))

set_option maxHeartbeats 1500000 in
private theorem actualWilsonSlabObservable_cyclicProjectedKernel {N T : ℕ} {S : Fin 3 → ℕ}
    [NeZero T] [∀ j, NeZero (S j)] (β : ℝ) (Q : ZMod T → C(SliceSpace S N × SliceSpace S N, ℂ)) :
    (∫ U : GaugeConfig N (lay T S),
      (boltzmannWeight β U : ℂ) * wilsonPeriodicSlabObservable Q U ∂(configHaar N (lay T S))) =
      ∫ V : ZMod T → SliceSpace S N, ∏ t : ZMod T,
        (∫ W : SliceGaugeGroup (S := S) (N := N), Q t (V t, sliceGauge W (V (t + 1))) *
          (slabWilsonWeight β (V t) (V (t + 1)) W : ℂ) ∂(vertexHaar S N))
        ∂(Measure.pi fun _ : ZMod T => sunProductHaar N (SliceLink S)) := by
  let Wt := ZMod T → Site4D (lay 1 S) → SUN N
  let Vt := ZMod T → SliceSpace S N
  let μW : Measure Wt := Measure.pi fun _ : ZMod T => Measure.pi fun _ : Site4D (lay 1 S) => sunHaar N
  let μV : Measure Vt := Measure.pi fun _ : ZMod T => sunProductHaar N (SliceLink S)
  let H : Wt × Vt → ℂ := fun z =>
    ∏ t : ZMod T, (slabWilsonWeight β (z.2 t) (z.2 (t + 1)) (z.1 t) : ℂ) *
      Q t (z.2 t, sliceGauge (z.1 t) (z.2 (t + 1)))
  have hPres : MeasurePreserving (blockField N T S) (configHaar N (lay T S)) (μW.prod μV) :=
    existingProductHaar_reindexes_time_space
  have hExact : H ∘ blockField N T S =
      fun U => (boltzmannWeight β U : ℂ) * wilsonPeriodicSlabObservable Q U := by
    funext U
    let z := blockField N T S U
    change (∏ t : ZMod T, (slabWilsonWeight β (z.2 t) (z.2 (t + 1)) (z.1 t) : ℂ) *
      Q t (z.2 t, sliceGauge (z.1 t) (z.2 (t + 1)))) =
      (boltzmannWeight β U : ℂ) *
        ∏ t : ZMod T, Q t (spatialSliceAt U t, sliceGauge (temporalVertexFieldAt U t)
          (spatialSliceAt U (t + (1 : ZMod T))))
    rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← actualWeight_separated β U]
    simp only [spatialSliceAt_lay, temporalVertexFieldAt_lay, z]
  have hInt : Integrable H (μW.prod μV) := by
    apply (hPres.integrable_comp_emb (blockField N T S).measurableEmbedding).mp
    rw [hExact]
    exact ((Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul
      (continuous_wilsonPeriodicSlabObservable (N := N) (L := lay T S) Q)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ U, H (blockField N T S U) ∂(configHaar N (lay T S)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun U => (congrFun hExact U).symm)
    _ = ∫ z, H z ∂(μW.prod μV) := hPres.integral_comp' H
    _ = ∫ V, ∫ W, H (W, V) ∂μW ∂μV := integral_prod_symm H hInt
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun V => ?_
      change (∫ W, ∏ t : ZMod T, (slabWilsonWeight β (V t) (V (t + 1)) (W t) : ℂ) *
        Q t (V t, sliceGauge (W t) (V (t + 1))) ∂μW) = _
      rw [integral_fintype_prod_eq_prod (fun t W =>
        (slabWilsonWeight β (V t) (V (t + 1)) W : ℂ) * Q t (V t, sliceGauge W (V (t + 1))))]
      simp only [mul_comm]

private theorem actualWilsonObservable_cyclicProjectedKernel {N T : ℕ} {S : Fin 3 → ℕ}
    [NeZero T] [∀ j, NeZero (S j)] (β : ℝ) (F : ZMod T → C(SliceSpace S N, ℂ)) :
    (∫ U : GaugeConfig N (lay T S),
      (boltzmannWeight β U : ℂ) * spatialWilsonPeriodicObservable F U ∂(configHaar N (lay T S))) =
      ∫ V : ZMod T → SliceSpace S N, ∏ t : ZMod T, F t (V t) *
        (∫ W : SliceGaugeGroup (S := S) (N := N),
          (slabWilsonWeight β (V t) (V (t + 1)) W : ℂ) ∂(vertexHaar S N))
        ∂(Measure.pi fun _ : ZMod T => sunProductHaar N (SliceLink S)) := by
  let Q (t : ZMod T) : C(SliceSpace S N × SliceSpace S N, ℂ) :=
    (F t).comp ⟨Prod.fst, continuous_fst⟩
  have hObs (U : GaugeConfig N (lay T S)) :
      wilsonPeriodicSlabObservable Q U = spatialWilsonPeriodicObservable F U := by
    unfold wilsonPeriodicSlabObservable spatialWilsonPeriodicObservable
    refine Finset.prod_congr rfl fun t _ => ?_
    rfl
  simpa only [hObs, Q, ContinuousMap.comp_apply, ContinuousMap.coe_mk, integral_const_mul] using
    actualWilsonSlabObservable_cyclicProjectedKernel (N := N) (T := T) (S := S) β Q

/-- The uninserted reduction is the unit-observable case of the same
product-Haar computation and uses precisely the same slab convention. -/
private theorem actualWilsonPartition_cyclicProjectedKernel {N T : ℕ} {S : Fin 3 → ℕ}
    [NeZero T] [∀ j, NeZero (S j)] (β : ℝ) :
    (partitionFunction N (lay T S) β : ℂ) =
      ∫ V : ZMod T → SliceSpace S N,
        ∏ t : ZMod T, (∫ W : SliceGaugeGroup (S := S) (N := N),
          (slabWilsonWeight β (V t) (V (t + 1)) W : ℂ) ∂(vertexHaar S N))
        ∂(Measure.pi fun _ : ZMod T => sunProductHaar N (SliceLink S)) := by
  unfold partitionFunction
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ U : GaugeConfig N (lay T S), (boltzmannWeight β U : ℂ) *
        spatialWilsonPeriodicObservable
          (N := N) (L := lay T S) (fun _ => 1) U ∂configHaar N (lay T S) := by
      apply integral_congr_ae
      filter_upwards with U
      have hOne : (∏ _ : ZMod T, (1 : ℂ)) = 1 := Finset.prod_const_one
      change (boltzmannWeight β U : ℂ) = (boltzmannWeight β U : ℂ) * (∏ _ : ZMod T, (1 : ℂ))
      rw [hOne, mul_one]
    _ = ∫ V : ZMod T → SliceSpace S N,
        ∏ t : ZMod T, (1 : ℂ) * (∫ W : SliceGaugeGroup (S := S) (N := N),
          (slabWilsonWeight β (V t) (V (t + 1)) W : ℂ) ∂(vertexHaar S N))
        ∂(Measure.pi fun _ : ZMod T => sunProductHaar N (SliceLink S)) :=
      actualWilsonObservable_cyclicProjectedKernel (N := N) (T := T) (S := S) β (fun _ => 1)
    _ = _ := by simp only [one_mul]

private theorem partitionFunction_hasSum_consExtent
    {N T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {β : ℝ} (hβ : 0 ≤ β)
    {ι : Type*} (e : HilbertBasis ι ℂ (gaugeFixed (S := S) (N := N))) :
    HasSum (fun j => ⟪e j, (spatialPhysicalWilsonTransfer β ^ T) (e j)⟫_ℂ)
      (@partitionFunction N (Fin.cons T S) (instNeZeroConsExtent T S) β : ℂ) := by
  cases T with
  | zero => exact ((NeZero.ne 0) rfl).elim
  | succ n =>
    rw [actualWilsonPartition_cyclicProjectedKernel (N := N) (T := n + 1) (S := S) β]
    exact spatialPhysicalWilsonTransfer_hasSum_periodicKernel hβ n e

theorem partitionFunction_congr {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ i, NeZero (L₁ i)] [∀ i, NeZero (L₂ i)] (h : L₁ = L₂) (β : ℝ) :
    partitionFunction N L₁ β = partitionFunction N L₂ β := by
  subst L₂
  rfl

private theorem periodicExtents_eta (L : Fin 4 → ℕ) :
    (Fin.cons (L 0) (fun j : Fin 3 => L j.succ) : Fin 4 → ℕ) = L := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Fin.cons_zero _ _
  · exact Fin.cons_succ _ _ _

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
  have hL : (Fin.cons (L 0) S : Fin 4 → ℕ) = L := periodicExtents_eta L
  have hZ := partitionFunction_congr (N := N) hL β
  have h := partitionFunction_hasSum_consExtent (T := L 0) (S := S) hβ e
  exact (congrArg Complex.ofReal hZ) ▸ h

private theorem periodicExtents_cases {P : (Fin 4 → ℕ) → Prop} (L : Fin 4 → ℕ)
    (h : ∀ (T : ℕ) (S : Fin 3 → ℕ), P (Fin.cons T S)) : P L := by
  exact periodicExtents_eta L ▸ h (L 0) (fun j => L j.succ)

set_option maxHeartbeats 900000 in
private theorem wilsonExpectationC_hasSum_orderedCons
    {N T : ℕ} {S : Fin 3 → ℕ} [NeZero T] [∀ j, NeZero (S j)] {β : ℝ} (hβ : 0 ≤ β)
    (F : ZMod T → C(SliceSpace S N, ℂ)) (hF : ∀ t g U, F t (sliceGauge g U) = F t U)
    {J : Type*} (e : HilbertBasis J ℂ (gaugeFixed (S := S) (N := N))) :
    HasSum (fun j => ⟪e j, spatialWilsonOrderedTransfer β F hF (e j)⟫_ℂ /
      (partitionFunction N (lay T S) β : ℂ))
      (wilsonExpectationC N (lay T S) β (spatialWilsonPeriodicObservable F)) := by
  cases T with
  | zero => exact ((NeZero.ne 0) rfl).elim
  | succ n =>
    have ht := spatialWilsonOrderedTransfer_hasSum_periodicKernel (S := S) (N := N) hβ n F hF e
    have hC := actualWilsonObservable_cyclicProjectedKernel (N := N) (T := n + 1) (S := S) β F
    unfold wilsonExpectationC
    rw [hC, div_eq_mul_inv]
    simpa only [div_eq_mul_inv] using ht.mul_right ((partitionFunction N (lay (n + 1) S) β : ℂ)⁻¹)

set_option maxHeartbeats 900000 in
/-- The genuine periodic Wilson Gibbs correlation of any family of
continuous gauge-invariant spatial observables is the normalized trace
of their ordered physical multipliers and one-step transfers. This is the
finite spatial-observable part of Lüscher's transfer-matrix formula. -/
theorem wilsonExpectationC_hasSum_spatialWilsonOrderedTransfer
    {N : ℕ} {L : Fin 4 → ℕ} [hL : ∀ i, NeZero (L i)] {β : ℝ} (hβ : 0 ≤ β)
    (F : ZMod (L 0) → C(SliceSpace (fun j : Fin 3 => L j.succ) N, ℂ))
    (hF : ∀ t g U, F t (sliceGauge g U) = F t U)
    {J : Type*} (e : HilbertBasis J ℂ (gaugeFixed (S := fun j : Fin 3 => L j.succ) (N := N))) :
    HasSum (fun j => ⟪e j, spatialWilsonOrderedTransfer β F hF (e j)⟫_ℂ /
      (partitionFunction N L β : ℂ)) (wilsonExpectationC N L β (spatialWilsonPeriodicObservable F)) := by
  let P (M : Fin 4 → ℕ) : Prop :=
    ∀ [hM : ∀ i, NeZero (M i)]
      (F' : ZMod (M 0) → C(SliceSpace (fun j : Fin 3 => M j.succ) N, ℂ))
      (hF' : ∀ t g U, F' t (sliceGauge g U) = F' t U)
      (e' : HilbertBasis J ℂ (gaugeFixed (S := fun j : Fin 3 => M j.succ) (N := N))),
        HasSum (fun j => ⟪e' j, spatialWilsonOrderedTransfer β F' hF' (e' j)⟫_ℂ /
          (partitionFunction N M β : ℂ)) (wilsonExpectationC N M β (spatialWilsonPeriodicObservable F'))
  have h : P L := by
    refine periodicExtents_cases (P := P) L ?_
    intro T S
    dsimp only [P]
    intro hTS F' hF' e'
    have hT : NeZero T := hTS 0
    have hS : ∀ j, NeZero (S j) := fun j => hTS j.succ
    exact @wilsonExpectationC_hasSum_orderedCons N T S hT hS β hβ F' hF' J e'
  exact @h hL F hF e

private theorem star_wilsonReal (x : ℝ) : star (x : ℂ) = (x : ℂ) :=
  Complex.conj_ofReal x

/-- The same true Wilson correlation is the normalized trace of the
source-oriented word. The adjoint reverses all factors; conjugating the
insertions is exactly cancelled by the real Wilson density. This is not
a trace-cyclicity assertion about the two noncommutative words. -/
theorem wilsonExpectationC_hasSum_sourceOrderedTransfer
    {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] {β : ℝ} (hβ : 0 ≤ β)
    (F : ZMod (L 0) → C(SliceSpace (fun j : Fin 3 => L j.succ) N, ℂ))
    (hF : ∀ t g U, F t (sliceGauge g U) = F t U)
    {J : Type*} (e : HilbertBasis J ℂ (gaugeFixed (S := fun j : Fin 3 => L j.succ) (N := N))) :
    HasSum (fun j => ⟪e j, spatialWilsonSourceOrderedTransfer β F hF (e j)⟫_ℂ /
      (partitionFunction N L β : ℂ)) (wilsonExpectationC N L β (spatialWilsonPeriodicObservable F)) := by
  let F' := fun t => star (F t)
  have hF' : ∀ t g U, F' t (sliceGauge g U) = F' t U := fun t => starSliceObservable_gauge (F t) (hF t)
  have h := (wilsonExpectationC_hasSum_spatialWilsonOrderedTransfer hβ F' hF' e).star
  have hObs : star (wilsonExpectationC N L β (spatialWilsonPeriodicObservable F')) =
      wilsonExpectationC N L β (spatialWilsonPeriodicObservable F) := by
    rw [wilsonExpectationC, wilsonExpectationC, star_div₀, star_wilsonReal]
    change (starRingEnd ℂ) (∫ U, (boltzmannWeight β U : ℂ) *
      spatialWilsonPeriodicObservable F' U ∂configHaar N L) / _ = _
    rw [← integral_conj]
    congr 1
    apply integral_congr_ae
    filter_upwards with U
    simp only [starRingEnd_apply, star_mul, star_wilsonReal, spatialWilsonPeriodicObservable,
      star_prod, F', ContinuousMap.star_apply, star_star]
    exact mul_comm _ _
  rw [hObs] at h
  convert h using 1
  funext j
  rw [spatialWilsonSourceOrderedTransfer_eq_star hβ, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, star_div₀, star_wilsonReal]
  exact congrArg (fun z : ℂ => z / (partitionFunction N L β : ℂ)) (inner_conj_symm _ _).symm

private theorem wilsonExpectationC_hasSum_slabCons
    {N T : ℕ} {S : Fin 3 → ℕ} [NeZero T] [∀ j, NeZero (S j)] {β : ℝ} (hβ : 0 ≤ β)
    (Q : ZMod T → C(SliceSpace S N × SliceSpace S N, ℂ))
    (hQ : ∀ t (g : SliceGaugeGroup (S := S) (N := N)) U V,
      Q t (sliceGauge g U, sliceGauge g V) = Q t (U, V))
    (hSep : IsSeparatedSlabObservable (Q (-1)))
    {J : Type*} (e : HilbertBasis J ℂ (gaugeFixed (S := S) (N := N))) :
    HasSum (fun j => ⟪e j, orderedWilsonSlabTransfer β Q (e j)⟫_ℂ /
      (partitionFunction N (lay T S) β : ℂ))
      (wilsonExpectationC N (lay T S) β (wilsonPeriodicSlabObservable Q)) := by
  cases T with
  | zero => exact ((NeZero.ne 0) rfl).elim
  | succ n =>
    let r := ZMod.finEquiv (n + 1)
    have hlast : Fin.last n + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Fin.val_last, Nat.mod_self, Fin.val_zero]
    have hz : r (Fin.last n) + 1 = 0 := by
      simpa only [map_add, map_one, map_zero] using congrArg r hlast
    have htlast : r (Fin.last n) = -1 :=
      add_right_cancel (hz.trans (neg_add_cancel (1 : ZMod (n + 1))).symm)
    have hSep' : IsSeparatedSlabObservable (Q (r (Fin.last n))) := by
      rw [htlast]
      exact hSep
    have ht := orderedWilsonSlabTransfer_hasSum_periodicKernel (S := S) (N := N) hβ n Q hQ hSep' e
    have hC := actualWilsonSlabObservable_cyclicProjectedKernel (N := N) (T := n + 1) (S := S) β Q
    unfold wilsonExpectationC
    rw [hC, div_eq_mul_inv]
    simpa only [div_eq_mul_inv] using ht.mul_right ((partitionFunction N (lay (n + 1) S) β : ℂ)⁻¹)

set_option maxHeartbeats 1000000 in
/-- The original finite periodic Wilson Gibbs observable on complete
time slabs is the normalized trace of the corresponding ordered
physical transfers. A separated closing slab includes the actual
time-like plaquette and supports even a time extent of one. -/
theorem wilsonExpectationC_hasSum_orderedWilsonSlabTransfer
    {N : ℕ} {L : Fin 4 → ℕ} [hL : ∀ i, NeZero (L i)] {β : ℝ} (hβ : 0 ≤ β)
    (Q : ZMod (L 0) → C(SliceSpace (fun j : Fin 3 => L j.succ) N ×
                           SliceSpace (fun j : Fin 3 => L j.succ) N, ℂ))
    (hQ : ∀ t g U V, Q t (sliceGauge g U, sliceGauge g V) = Q t (U, V))
    (hSep : IsSeparatedSlabObservable (Q (-1)))
    {J : Type*} (e : HilbertBasis J ℂ (gaugeFixed (S := fun j : Fin 3 => L j.succ) (N := N))) :
    HasSum (fun j => ⟪e j, orderedWilsonSlabTransfer β Q (e j)⟫_ℂ /
      (partitionFunction N L β : ℂ)) (wilsonExpectationC N L β (wilsonPeriodicSlabObservable Q)) := by
  let P (M : Fin 4 → ℕ) : Prop :=
    ∀ [hM : ∀ i, NeZero (M i)]
      (Q' : ZMod (M 0) → C(SliceSpace (fun j : Fin 3 => M j.succ) N ×
                             SliceSpace (fun j : Fin 3 => M j.succ) N, ℂ))
      (hQ' : ∀ t g U V, Q' t (sliceGauge g U, sliceGauge g V) = Q' t (U, V))
      (hSep' : IsSeparatedSlabObservable (Q' (-1)))
      (e' : HilbertBasis J ℂ (gaugeFixed (S := fun j : Fin 3 => M j.succ) (N := N))),
        HasSum (fun j => ⟪e' j, orderedWilsonSlabTransfer β Q' (e' j)⟫_ℂ /
          (partitionFunction N M β : ℂ)) (wilsonExpectationC N M β (wilsonPeriodicSlabObservable Q'))
  have h : P L := by
    refine periodicExtents_cases (P := P) L ?_
    intro T S
    dsimp only [P]
    intro hTS Q' hQ' hSep' e'
    have hT : NeZero T := hTS 0
    have hS : ∀ j, NeZero (S j) := fun j => hTS j.succ
    exact @wilsonExpectationC_hasSum_slabCons N T S hT hS β hβ Q' hQ' hSep' J e'
  exact @h hL Q hQ hSep e

/-- Actual time-like plaquette insertions therefore give the normalized
physical ordered trace, with one whole transfer step per plaquette. -/
theorem wilsonExpectationC_hasSum_orderedTimelikePlaquettes
    {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] {β : ℝ} (hβ : 0 ≤ β)
    (p : ZMod (L 0) → SliceLink (fun j : Fin 3 => L j.succ))
    {J : Type*} (e : HilbertBasis J ℂ (gaugeFixed (S := fun j : Fin 3 => L j.succ) (N := N))) :
    HasSum (fun j => ⟪e j, orderedWilsonSlabTransfer β
      (fun t => timelikePlaquetteOnPair (p t)) (e j)⟫_ℂ / (partitionFunction N L β : ℂ))
      (wilsonExpectationC N L β (wilsonPeriodicSlabObservable (fun t => timelikePlaquetteOnPair (p t)))) :=
  wilsonExpectationC_hasSum_orderedWilsonSlabTransfer hβ (fun t => timelikePlaquetteOnPair (p t))
    (fun t g U V => timelikePlaquetteOnPair_gaugeBoth (p t) U V g)
    (timelikePlaquetteOnPair_isSeparated (p (-1))) e

/-- On an actual four-dimensional configuration the slab formula for a
time-like plaquette is the existing periodic plaquette holonomy at that
site, with the original spatial and temporal link orientations. -/
theorem timelikePlaquetteOnOriginalField_matchesHolonomy
    {N T : ℕ} {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]
    (U : GaugeConfig N (Fin.cons T S)) (t : ZMod T) (x : Site4D (sliceLengths S)) (j : Fin 3) :
    timelikePlaquetteOnPair (N := N) ⟨(x, j.succ), Fin.succ_ne_zero j⟩
        (spatialSliceAt U t, sliceGauge (temporalVertexFieldAt U t) (spatialSliceAt U (t + (1 : ZMod T)))) =
      ((1 - (plaquetteHolonomy U
        ⟨(Fin.cons t (fun k => x k.succ), 0, j.succ), Fin.succ_pos j⟩).1.trace.re / (N : ℝ) : ℝ) : ℂ) := by
  let p : SliceLink S := ⟨(x, j.succ), Fin.succ_ne_zero j⟩
  let u : Site4D (lay T S) := Fin.cons t (fun k => x k.succ)
  have hx : timeSite T S u = (t, x) := timeSite_insertTime t x
  let V := timeLayer N T S U
  let B := blockField N T S U
  have hHol : plaquetteHolonomy U ⟨(u, 0, j.succ), Fin.succ_pos j⟩ =
      V t (x, 0) * V (t + 1) (x, j.succ) *
        (V t (shiftSite x j.succ, 0))⁻¹ * (V t (x, j.succ))⁻¹ := by
    have h := actualTemporalPlaquette_reindexes U u j
    dsimp only at h
    simpa only [hx] using h
  calc
    _ = timelikePlaquetteOnPair p (B.2 t, sliceGauge (B.1 t) (B.2 (t + 1))) :=
      congrArg (timelikePlaquetteOnPair p) <|
        Prod.ext (spatialSliceAt_lay U t) <|
          congrArg₂ (@sliceGauge S inferInstance N) (temporalVertexFieldAt_lay U t)
            (spatialSliceAt_lay U (t + 1))
    _ = _ := by
      rw [timelikePlaquetteOnPair_apply, sliceGauge_apply]
      change ((1 - (B.1 t x * B.2 (t + 1) p * (B.1 t (shiftSite x j.succ))⁻¹ *
        (B.2 t p)⁻¹).1.trace.re / (N : ℝ) : ℝ) : ℂ) = _
      rw [hHol]
      simp only [B, V, existingSpatialFieldProjection, existingTemporalFieldProjection, p]

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
