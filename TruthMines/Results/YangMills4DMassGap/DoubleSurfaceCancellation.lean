module

public import TruthMines.Results.YangMills4DMassGap.NormalizedPlaquetteWeight
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Logic.Function.DependsOn

/-! Exact two-copy expansion under the product Haar measure.
Only occupied plaquettes whose link support can join the two marked
observables contribute. The proof swaps the replicas on an entire
occupied-link component; it does not assume independence in the
interacting law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset SimpleGraph
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

namespace TruthMines.Results.YangMills4DMassGap

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

/-- Adjacency of distinct actual link labels on a common occupied plaquette. -/
def occupiedLinkGraph (C : Finset (Plaquette4D L)) : SimpleGraph (Link4D L) where
  Adj e f := e ≠ f ∧ ∃ p ∈ C, ∃ i j : Fin 4, plaquetteEdge p i = e ∧ plaquetteEdge p j = f
  symm := by
    constructor
    rintro e f ⟨hne, p, hp, i, j, hi, hj⟩
    exact ⟨hne.symm, p, hp, j, i, hj, hi⟩
  loopless := by
    constructor
    intro e h
    exact h.1 rfl

/-- Linking permits a zero-length path when the marked supports overlap. -/
def doubleSurfaceLinks (C : Finset (Plaquette4D L))
    (S T : Finset (Link4D L)) : Prop :=
  ∃ e ∈ S, ∃ f ∈ T, (occupiedLinkGraph C).Reachable e f

private def reachedLinks (C : Finset (Plaquette4D L)) (S : Finset (Link4D L)) :
    Finset (Link4D L) := by
  classical
  exact Finset.univ.filter fun e => ∃ f ∈ S, (occupiedLinkGraph C).Reachable f e

private theorem mem_reachedLinks {C : Finset (Plaquette4D L)} {S : Finset (Link4D L)}
    {e : Link4D L} :
    e ∈ reachedLinks C S ↔ ∃ f ∈ S, (occupiedLinkGraph C).Reachable f e := by
  simp [reachedLinks]

private theorem reachedLinks_includes (C : Finset (Plaquette4D L)) (S : Finset (Link4D L)) :
    S ⊆ reachedLinks C S := fun e he => mem_reachedLinks.mpr ⟨e, he, .refl _⟩

private theorem reachedLinks_face {C : Finset (Plaquette4D L)} {S : Finset (Link4D L)}
    {p : Plaquette4D L} (hp : p ∈ C) (i j : Fin 4)
    (hi : plaquetteEdge p i ∈ reachedLinks C S) :
    plaquetteEdge p j ∈ reachedLinks C S := by
  obtain ⟨f, hf, hpath⟩ := mem_reachedLinks.mp hi
  by_cases h : plaquetteEdge p i = plaquetteEdge p j
  · rwa [← h]
  · exact mem_reachedLinks.mpr ⟨f, hf, hpath.trans
      (SimpleGraph.Adj.reachable (G := occupiedLinkGraph C)
        ⟨h, p, hp, i, j, rfl, rfl⟩)⟩

def replicaSwapIndex (W : Finset (Link4D L)) : Link4D L ⊕ Link4D L ≃ Link4D L ⊕ Link4D L :=
  let f : Link4D L ⊕ Link4D L → Link4D L ⊕ Link4D L :=
    Sum.elim (fun e => if e ∈ W then Sum.inr e else Sum.inl e)
      (fun e => if e ∈ W then Sum.inl e else Sum.inr e)
  ⟨f, f, by rintro (e | e) <;> by_cases h : e ∈ W <;> simp [f, h],
    by rintro (e | e) <;> by_cases h : e ∈ W <;> simp [f, h]⟩

/-- Swap the two original link variables precisely on the selected link set. -/
def replicaSwap (W : Finset (Link4D L)) :
    (GaugeConfig 2 L × GaugeConfig 2 L) ≃ᵐ (GaugeConfig 2 L × GaugeConfig 2 L) :=
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : Link4D L ⊕ Link4D L => SUN 2)
  E.symm.trans ((MeasurableEquiv.piCongrLeft
    (fun _ : Link4D L ⊕ Link4D L => SUN 2) (replicaSwapIndex W)).trans E)

omit [∀ i, NeZero (L i)] in
theorem replicaSwap_fst (W : Finset (Link4D L)) (q : GaugeConfig 2 L × GaugeConfig 2 L)
    (e : Link4D L) :
    (replicaSwap W q).1 e = if e ∈ W then q.2 e else q.1 e := by
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : Link4D L ⊕ Link4D L => SUN 2)
  change MeasurableEquiv.piCongrLeft (fun _ : Link4D L ⊕ Link4D L => SUN 2)
    (replicaSwapIndex W) (E.symm q) (Sum.inl e) = _
  by_cases h : e ∈ W
  · have he : replicaSwapIndex W (Sum.inr e) = Sum.inl e := by simp [replicaSwapIndex, h]
    rw [← he, MeasurableEquiv.piCongrLeft_apply_apply, ite_eq_left h]
    rfl
  · have he : replicaSwapIndex W (Sum.inl e) = Sum.inl e := by simp [replicaSwapIndex, h]
    rw [← he, MeasurableEquiv.piCongrLeft_apply_apply, ite_eq_right h]
    rfl

omit [∀ i, NeZero (L i)] in
theorem replicaSwap_snd (W : Finset (Link4D L)) (q : GaugeConfig 2 L × GaugeConfig 2 L)
    (e : Link4D L) :
    (replicaSwap W q).2 e = if e ∈ W then q.1 e else q.2 e := by
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : Link4D L ⊕ Link4D L => SUN 2)
  change MeasurableEquiv.piCongrLeft (fun _ : Link4D L ⊕ Link4D L => SUN 2)
    (replicaSwapIndex W) (E.symm q) (Sum.inr e) = _
  by_cases h : e ∈ W
  · have he : replicaSwapIndex W (Sum.inl e) = Sum.inr e := by simp [replicaSwapIndex, h]
    rw [← he, MeasurableEquiv.piCongrLeft_apply_apply, ite_eq_left h]
    rfl
  · have he : replicaSwapIndex W (Sum.inr e) = Sum.inr e := by simp [replicaSwapIndex, h]
    rw [← he, MeasurableEquiv.piCongrLeft_apply_apply, ite_eq_right h]
    rfl

theorem measurePreserving_replicaSwap (W : Finset (Link4D L)) :
    MeasurePreserving (replicaSwap W)
      ((configHaar 2 L).prod (configHaar 2 L)) ((configHaar 2 L).prod (configHaar 2 L)) := by
  unfold replicaSwap configHaar
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Link4D L ⊕ Link4D L => sunHaar 2)).comp
    ((measurePreserving_piCongrLeft (fun _ : Link4D L ⊕ Link4D L => sunHaar 2)
      (replicaSwapIndex W)).comp
        (measurePreserving_sumPiEquivProdPi_symm (fun _ : Link4D L ⊕ Link4D L => sunHaar 2)))

/-- The exact doubled active factor, with the constant (empty-face) term removed. -/
def doublePlaquetteActive (b : ℝ) (p : Plaquette4D L)
    (q : GaugeConfig 2 L × GaugeConfig 2 L) : ℂ :=
  (normalizedPlaquetteFactor b q.1 p * normalizedPlaquetteFactor b q.2 p : ℝ) - 1

omit [∀ i, NeZero (L i)] in
theorem continuous_doublePlaquetteActive (b : ℝ) (p : Plaquette4D L) :
    Continuous (doublePlaquetteActive b p) :=
  (Complex.continuous_ofReal.comp
    (((continuous_normalizedPlaquetteFactor b p).comp continuous_fst).mul
      ((continuous_normalizedPlaquetteFactor b p).comp continuous_snd))).sub continuous_const

private theorem normalizedPlaquetteFactor_eq_of_agreement (b : ℝ)
    (p : Plaquette4D L) {U V : GaugeConfig 2 L}
    (h : ∀ i : Fin 4, U (plaquetteEdge p i) = V (plaquetteEdge p i)) :
    normalizedPlaquetteFactor b U p = normalizedPlaquetteFactor b V p := by
  rw [normalizedPlaquetteFactor, normalizedPlaquetteFactor, plaquetteHolonomy_eq_of_edge_agreement p h]

private theorem doublePlaquetteActive_swap (b : ℝ) {C : Finset (Plaquette4D L)}
    (S : Finset (Link4D L)) {p : Plaquette4D L} (hp : p ∈ C)
    (q : GaugeConfig 2 L × GaugeConfig 2 L) :
    doublePlaquetteActive b p (replicaSwap (reachedLinks C S) q) = doublePlaquetteActive b p q := by
  by_cases h : ∃ i : Fin 4, plaquetteEdge p i ∈ reachedLinks C S
  · obtain ⟨i, hi⟩ := h
    have h₁ : normalizedPlaquetteFactor b (replicaSwap (reachedLinks C S) q).1 p =
        normalizedPlaquetteFactor b q.2 p :=
      normalizedPlaquetteFactor_eq_of_agreement b p (fun j => by
        rw [replicaSwap_fst, ite_eq_left (reachedLinks_face hp i j hi)])
    have h₂ : normalizedPlaquetteFactor b (replicaSwap (reachedLinks C S) q).2 p =
        normalizedPlaquetteFactor b q.1 p :=
      normalizedPlaquetteFactor_eq_of_agreement b p (fun j => by
        rw [replicaSwap_snd, ite_eq_left (reachedLinks_face hp i j hi)])
    rw [doublePlaquetteActive, doublePlaquetteActive, h₁, h₂, mul_comm (normalizedPlaquetteFactor b q.2 p)]
  · have h₁ : normalizedPlaquetteFactor b (replicaSwap (reachedLinks C S) q).1 p =
        normalizedPlaquetteFactor b q.1 p :=
      normalizedPlaquetteFactor_eq_of_agreement b p (fun j => by
        rw [replicaSwap_fst, ite_eq_right (fun hj => h ⟨j, hj⟩)])
    have h₂ : normalizedPlaquetteFactor b (replicaSwap (reachedLinks C S) q).2 p =
        normalizedPlaquetteFactor b q.2 p :=
      normalizedPlaquetteFactor_eq_of_agreement b p (fun j => by
        rw [replicaSwap_snd, ite_eq_right (fun hj => h ⟨j, hj⟩)])
    rw [doublePlaquetteActive, doublePlaquetteActive, h₁, h₂]

def doubleSurfaceIntegrand (b : ℝ) (C : Finset (Plaquette4D L))
    (F G : GaugeConfig 2 L → ℂ) (q : GaugeConfig 2 L × GaugeConfig 2 L) : ℂ :=
  (F q.1 - F q.2) * (G q.1 - G q.2) * ∏ p ∈ C, doublePlaquetteActive b p q

/-- The signed full double-surface activity, including both observable differences. -/
def doubleSurfaceActivity (b : ℝ) (C : Finset (Plaquette4D L))
    (F G : GaugeConfig 2 L → ℂ) : ℂ :=
  ∫ q, doubleSurfaceIntegrand b C F G q ∂(configHaar 2 L).prod (configHaar 2 L)

omit [∀ i, NeZero (L i)] in
theorem continuous_doubleSurfaceIntegrand (b : ℝ) (C : Finset (Plaquette4D L))
    {F G : GaugeConfig 2 L → ℂ} (hF : Continuous F) (hG : Continuous G) :
    Continuous (doubleSurfaceIntegrand b C F G) :=
  (((hF.comp continuous_fst).sub (hF.comp continuous_snd)).mul
    ((hG.comp continuous_fst).sub (hG.comp continuous_snd))).mul
      (continuous_finsetProd _ fun p _ => continuous_doublePlaquetteActive b p)

/-- If no occupied-link path joins the two marked supports, the exact
activity vanishes under the partial replica swap. -/
theorem doubleSurfaceActivity_eq_zero_of_not_links (b : ℝ) (C : Finset (Plaquette4D L))
    {S T : Finset (Link4D L)} {F G : GaugeConfig 2 L → ℂ}
    (hF : DependsOn F (S : Set (Link4D L))) (hG : DependsOn G (T : Set (Link4D L)))
    (h : ¬ doubleSurfaceLinks C S T) : doubleSurfaceActivity b C F G = 0 := by
  let W := reachedLinks C S
  have hs : S ⊆ W := reachedLinks_includes C S
  have ht (e : Link4D L) (he : e ∈ T) : e ∉ W := by
    intro hw
    obtain ⟨f, hf, hfpath⟩ := mem_reachedLinks.mp hw
    exact h ⟨f, hf, e, he, hfpath⟩
  have hswap (q : GaugeConfig 2 L × GaugeConfig 2 L) :
      doubleSurfaceIntegrand b C F G (replicaSwap W q) = - doubleSurfaceIntegrand b C F G q := by
    have hF₁ : F (replicaSwap W q).1 = F q.2 :=
      hF (fun e he => by rw [replicaSwap_fst, ite_eq_left (hs he)])
    have hF₂ : F (replicaSwap W q).2 = F q.1 :=
      hF (fun e he => by rw [replicaSwap_snd, ite_eq_left (hs he)])
    have hG₁ : G (replicaSwap W q).1 = G q.1 :=
      hG (fun e he => by rw [replicaSwap_fst, ite_eq_right (ht e he)])
    have hG₂ : G (replicaSwap W q).2 = G q.2 :=
      hG (fun e he => by rw [replicaSwap_snd, ite_eq_right (ht e he)])
    have hp : (∏ p ∈ C, doublePlaquetteActive b p (replicaSwap W q)) =
        ∏ p ∈ C, doublePlaquetteActive b p q :=
      Finset.prod_congr rfl (fun p hp => doublePlaquetteActive_swap b S hp q)
    unfold doubleSurfaceIntegrand
    rw [hF₁, hF₂, hG₁, hG₂, hp]
    ring
  have he := (measurePreserving_replicaSwap W).integral_comp'
    (doubleSurfaceIntegrand b C F G)
  simp_rw [hswap, integral_neg] at he
  unfold doubleSurfaceActivity
  linear_combination (-1/2 : ℂ) * he

end TruthMines.Results.YangMills4DMassGap
