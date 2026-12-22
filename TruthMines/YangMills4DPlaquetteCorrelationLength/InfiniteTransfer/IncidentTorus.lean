module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.IncidentWeight
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.LimitLaw

/-!
# Cancelling the incident plaquette factors on large periodic Wilson tori

On tori with all periods at least two, exactly six distinct plaquettes
contain the selected link. Cancelling their factors leaves a density
independent of that link. The identity below is for the actual finite
Wilson probability law, including its normalization.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson
open MeasureTheory Filter
open scoped Matrix Topology

variable {N : ℕ}

namespace Incident

variable (e : Edge) {L : Fin 4 → ℕ}

/-- Image of an infinite link in the periodic lattice. -/
def wrap (L : Fin 4 → ℕ) (p : LinkZ4) : Link4D L :=
  (periodicLiftSite L p.1, p.2)

private def project (L : Fin 4 → ℕ) (a : Face e) : Plaquette4D L :=
  ⟨(periodicLiftSite L (anchor e a), lo e a, hi e a), ordered e a⟩

private theorem shift_injective (j : Fin 4) : Function.Injective (fun x : Site4D L => shiftSite x j) := by
  intro x y h
  funext i
  have hi := congrFun h i
  by_cases he : i = j
  · subst i
    simpa [shiftSite] using hi
  · simpa [shiftSite, Function.update_of_ne he] using hi

private theorem project_injective (hL : ∀ i, 1 < L i) : Function.Injective (project e L) := by
  rintro ⟨j,b⟩ ⟨k,c⟩ h
  have hl : min e.val.2 j.val = min e.val.2 k.val :=
    congrArg (fun a : Plaquette4D L => a.val.2.1) h
  have hh : max e.val.2 j.val = max e.val.2 k.val :=
    congrArg (fun a : Plaquette4D L => a.val.2.2) h
  have hjk : j = k := by
    apply Subtype.ext
    simp only [min_def, max_def] at hl hh
    split_ifs at hl hh <;> omega
  subst k
  have ha : periodicLiftSite L (anchor e (j,b)) j.val =
      periodicLiftSite L (anchor e (j,c)) j.val :=
    congrArg (fun a : Plaquette4D L => a.val.1 j.val) h
  have : Fact (1 < L j.val) := ⟨hL _⟩
  cases b <;> cases c
  · rfl
  · have h' := ha.symm
    simp [periodicLiftSite, anchor] at h'
  · simp [periodicLiftSite, anchor] at ha
  · rfl

private theorem hit {x : Site4D L} (j : {k : Fin 4 // k ≠ e.val.2})
    (hx : x = periodicLiftSite L e.upper.1 ∨ shiftSite x j.val = periodicLiftSite L e.upper.1) :
    ∃ b : Bool, periodicLiftSite L (anchor e (j,b)) = x := by
  rcases hx with rfl | h
  · exact ⟨false, rfl⟩
  · refine ⟨true, shift_injective j.val ?_⟩
    dsimp only
    rw [← periodicLiftSite_shiftSiteZ4, anchor_back, h]

private theorem off_project {p : Plaquette4D L}
    (hp : p ∉ Finset.univ.image (project e L))
    (U V : GaugeConfig N L) (h : ∀ a, a ≠ wrap L e.upper → U a = V a) :
    plaquetteHolonomy U p = plaquetteHolonomy V p := by
  rcases p with ⟨⟨x,i,j⟩, hij⟩
  change i < j at hij
  have h₁ (a : Site4D L) (ha : a = x ∨ a = shiftSite x j) : (a,i) ≠ wrap L e.upper := by
    intro he
    have hdir : i = e.val.2 := congrArg Prod.snd he
    have he' : a = periodicLiftSite L e.upper.1 := congrArg Prod.fst he
    subst i
    obtain ⟨b, hb⟩ := hit e (x := x) ⟨j, hij.ne'⟩ (ha.elim
      (fun hax => Or.inl (hax.symm.trans he')) (fun hax => Or.inr (hax.symm.trans he')))
    apply hp
    refine Finset.mem_image.mpr ⟨(⟨j, hij.ne'⟩, b), Finset.mem_univ _, Subtype.ext ?_⟩
    exact Prod.ext hb (Prod.ext (min_eq_left hij.le) (max_eq_right hij.le))
  have h₂ (a : Site4D L) (ha : a = x ∨ a = shiftSite x i) : (a,j) ≠ wrap L e.upper := by
    intro he
    have hdir : j = e.val.2 := congrArg Prod.snd he
    have he' : a = periodicLiftSite L e.upper.1 := congrArg Prod.fst he
    subst j
    obtain ⟨b, hb⟩ := hit e (x := x) ⟨i, hij.ne⟩ (ha.elim
      (fun hax => Or.inl (hax.symm.trans he')) (fun hax => Or.inr (hax.symm.trans he')))
    apply hp
    refine Finset.mem_image.mpr ⟨(⟨i, hij.ne⟩, b), Finset.mem_univ _, Subtype.ext ?_⟩
    exact Prod.ext hb (Prod.ext (min_eq_right hij.le) (max_eq_left hij.le))
  simp only [plaquetteHolonomy, h _ (h₁ x (Or.inl rfl)), h _ (h₁ _ (Or.inr rfl)),
    h _ (h₂ x (Or.inl rfl)), h _ (h₂ _ (Or.inr rfl))]

private theorem lift_cost (U : GaugeConfig N L) (a : Face e) :
    cost e a (periodicLiftConfig U) =
    1 - (plaquetteHolonomy U (project e L a)).1.trace.re / N := by
  simp only [cost, infinitePlaquetteHolonomy, periodicLiftConfig,
    periodicLiftSite_shiftSiteZ4, project, plaquetteHolonomy]

variable [∀ i, NeZero (L i)]

theorem action_difference (hL : ∀ i, 1 < L i) (β : ℝ)
    (U V : GaugeConfig N L) (h : ∀ a, a ≠ wrap L e.upper → U a = V a) :
    wilsonAction β U - wilsonAction β V =
      β * ((∑ a : Face e, cost e a (periodicLiftConfig U)) -
        ∑ a : Face e, cost e a (periodicLiftConfig V)) := by
  unfold wilsonAction
  rw [← mul_sub]
  apply congrArg (β * ·)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  symm
  refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ (Finset.univ.image (project e L))) ?_)
  · rw [Finset.sum_image (project_injective e hL).injOn]
    exact Finset.sum_congr rfl fun a _ => by rw [lift_cost, lift_cost]
  · intro p _ hp
    rw [off_project e hp U V h, sub_self]

private theorem weight_cancel (hL : ∀ i, 1 < L i) (β : ℝ)
    (U V : GaugeConfig N L) (h : ∀ a, a ≠ wrap L e.upper → U a = V a) :
    (boltzmannWeight β U : ℂ) * (weight e β (periodicLiftConfig U))⁻¹ =
    (boltzmannWeight β V : ℂ) * (weight e β (periodicLiftConfig V))⁻¹ := by
  have he := action_difference e hL β U V h
  simp only [boltzmannWeight, weight, ContinuousMap.coe_mk, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, ← Real.exp_neg, ← Real.exp_add]
  congr 2
  linarith

/-- Free left translations at the selected edge on a finite torus once the
six plaquette factors have been divided out. -/
theorem finite_rotate (hL : ∀ i, 1 < L i) (β : ℝ)
    (r : SUN N) (F : GaugeConfig N L → ℂ) :
    wilsonExpectationC N L β (fun U => (weight e β (periodicLiftConfig U))⁻¹ *
      F (Function.update U (wrap L e.upper) (r * U (wrap L e.upper)))) =
    wilsonExpectationC N L β (fun U => (weight e β (periodicLiftConfig U))⁻¹ * F U) := by
  let R : GaugeConfig N L := Function.update 1 (wrap L e.upper) r
  have hR (U : GaugeConfig N L) (a : Link4D L) (ha : a ≠ wrap L e.upper) :
      U a = (R * U) a := by simp [R, Function.update_of_ne ha]
  have hu (U : GaugeConfig N L) :
      Function.update U (wrap L e.upper) (r * U (wrap L e.upper)) = R * U := by
    funext a
    by_cases ha : a = wrap L e.upper
    · subst a
      simp [R]
    · rw [Function.update_of_ne ha]
      exact hR U a ha
  unfold wilsonExpectationC
  apply congrArg (· / _)
  conv_rhs => rw [← integral_mul_left_eq_self _ R]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [hu, ← mul_assoc, weight_cancel e hL β U (R * U) (hR U), mul_assoc]

end Incident

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
