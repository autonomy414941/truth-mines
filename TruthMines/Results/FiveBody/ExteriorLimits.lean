module

public import TruthMines.Results.FiveBody.ExteriorAxis

/-!
# Position and momentum bounds for all six outer orders
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

structure OuterBound (o : Exterior) (P R V : ℝ) : Prop where
  last : ‖o.1‖ ≤ R
  first : ‖o.2.1.1‖ ≤ P
  fstMom : ‖o.2.1.2‖ ≤ V
  sndMom : ‖o.2.2‖ ≤ V

def OuterScale (m : Masses) (U F : ℝ) :=
  ∀ h e, (firstOuter m h e).μ*(2*U) ≤ F ∧ (lastOuter m h e).μ*(2*U) ≤ F

lemma outer_scale_eventually (m : Masses) (U : ℝ) :
    ∀ᶠ F in atTop, OuterScale m U F := by
  have he (h : Grouping) : ∀ᶠ F : ℝ in atTop, ∀ e,
      (firstOuter m h e).μ*(2*U) ≤ F ∧ (lastOuter m h e).μ*(2*U) ≤ F :=
    eventually_all.mpr fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
  filter_upwards [he .triple,he .two] with F h₁ h₂ h
  cases h <;> assumption

variable {F P R V U : ℝ} {m : Masses} {e : Arrangement} {z : Centers} {h : Grouping}

lemma outer_bound (hc : OuterScale m U F) (hv : 0 ≤ V)
    (hq : ∀ i, ‖(z i).1‖ ≤ R) (hu : ∀ i, ‖(z i).2‖ ≤ U*V)
    (hr : 2*R ≤ F*V) (hp : ‖(outerData m h e z).2.1.1‖ ≤ P) :
    OuterBound (outerData m h e z) P (F*V) (F*V) := by
  let a := firstOuter m h e
  let b := lastOuter m h e
  have hg (p : PairMass) (hh : p.μ*(2*U) ≤ F) {x y : Space}
      (hx : ‖x‖ ≤ U*V) (hy : ‖y‖ ≤ U*V) :
      ‖p.μ • (y-x)‖ ≤ F*V := by
    rw [norm_smul,Real.norm_of_nonneg p.μ_pos.le]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le_of_le hy hx) p.μ_pos.le).trans
    linarith only [mul_le_mul_of_nonneg_right hh hv]
  refine ⟨?_,hp,hg a (hc h e).1 (hu _) (hu _),
    hg b (hc h e).2 (a.center_norm (hu _) (hu _)) (hu _)⟩
  rw [two_mul] at hr
  exact (norm_sub_le_of_le (hq (e 2)) (a.center_norm (hq (e 0)) (hq (e 1)))).trans hr

lemma wide_bound (hc : OuterScale m U F) (hv : 0 ≤ V)
    (hq : ∀ i, ‖(z i).1‖ ≤ R) (hu : ∀ i, ‖(z i).2‖ ≤ U*V)
    (hr : 2*R ≤ F*V) :
    OuterBound (outerData m h e z) (F*V) (F*V) (F*V) := by
  refine outer_bound hc hv hq hu hr ?_
  rw [two_mul] at hr
  exact (norm_sub_le_of_le (hq (e 1)) (hq (e 0))).trans hr

lemma center_speed {X : System} {t : ℝ} (hs : X.OuterSpeeds m U t) :
    ∀ i, ‖(tripleCenters X m t i).2‖ ≤ U := by
  intro i
  fin_cases i
  · exact hs.triple
  · exact hs.left
  · exact hs.right

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) {q u : ℝ → Config ι} {t : ℝ}

lemma labeled_positions (hq : ‖q t‖ ≤ R) (h : Grouping) :
    ∀ i, ‖((hierarchy (labelMasses M hm p) h (pack p (q t,u t))).1 i).1‖ ≤ R := by
  let m := labelMasses M hm p
  have hh (i : Fin 5) := (norm_le_pi_norm (q t) (p i)).trans hq
  intro i
  cases h <;> fin_cases i
  · exact m.triple.center_norm (m.pair.center_norm (hh 0) (hh 1)) (hh 2)
  · exact hh 3
  · exact hh 4
  · exact m.pair.center_norm (hh 0) (hh 1)
  · exact hh 2
  · exact m.outer.center_norm (hh 3) (hh 4)

lemma triple_position (hq : ‖q t‖ ≤ R) :
    ∀ i, ‖(tripleCenters (labeled q u p) (labelMasses M hm p) t i).1‖ ≤ R :=
  labeled_positions hm p hq .triple

end PhaseChange
end TruthMines.FiveBody
