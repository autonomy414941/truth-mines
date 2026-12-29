module

public import TruthMines.Results.FiveBody.HardCoverage

/-!
# Choosing a primary pair near a triple test

If the closest pair does not form an admissible group, one of its
members is matched to an outsider. Use that match and retain the other
endpoint. The remaining member witnesses a nearby exterior center.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

open TruthMines.FiveBody.System

omit [Fintype ι] in
lemma triple_offset (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (t : ℝ)
    (hx : ‖q t (p 1)-q t (p 0)‖ ≤ D/2) (hy : ‖q t (p 2)-q t (p 0)‖ ≤ D/2) :
    ‖((labeled q u p).y (labelMasses M hm p)).q t‖ ≤ D := by
  let m := (labelMasses M hm p).pair
  exact (norm_sub_le_norm_sub_add_norm_sub (q t (p 2)) (q t (p 0))
    (m.center (q t (p 0)) (q t (p 1)))).trans
      ((add_le_add hy ((pair_dist m _ _).1.trans hx)).trans_eq (add_halves _))

omit [Fintype ι] in
lemma fourth_center (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (t : ℝ)
    (h₀ : p 0 ≠ i) (h₁ : p 1 ≠ i) (h₂ : p 2 ≠ i)
    (hx : ‖q t (p 1)-q t (p 0)‖ ≤ D/2) (hy : ‖q t (p 2)-q t (p 0)‖ ≤ D/2)
    (hz : ‖q t i-q t (p 0)‖ ≤ D/2) :
    (labeled q u p).clearance₃ (labelMasses M hm p) t ≤ 2*D := by
  let X := labeled q u p
  let m := labelMasses M hm p
  have hh : ‖q t i-(X.binary m).q t‖ ≤ D :=
    (norm_sub_le_norm_sub_add_norm_sub _ (q t (p 0)) _).trans
      ((add_le_add hz ((pair_dist m.pair _ _).1.trans hx)).trans_eq (add_halves _))
  have hg : ‖(X.binary m).q t-(X.cluster m).q t‖ ≤ D :=
    (pair_dist m.triple _ _).1.trans (triple_offset hm p q u t hx hy)
  have he : ‖q t i-(X.cluster m).q t‖ ≤ 2*D :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add hh hg).trans_eq (two_mul _).symm)
  obtain ⟨a,rfl⟩ := p.surjective i
  fin_cases a
  · contradiction
  · contradiction
  · contradiction
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans he)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans he)

def Crossed (hm : ∀ i, 0 < M i) (G v : ℝ) (q u : ℝ → Config ι) (t : ℝ) :=
  ∃ f : Fin 5 ≃ ι, Primary f G v (q t) ∧
    ‖((labeled q u f).y (labelMasses M hm f)).q t‖ ≤ G/v^2 ∧
    (labeled q u f).clearance₃ (labelMasses M hm f) t ≤ 2*(G/v^2)

omit [Fintype ι] in
lemma crossed_of_partner (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (hg : 2 ≤ G)
    {a b : ι} (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a)
    (hib : i ≠ b) (hjb : j ≠ b) (hab : a ≠ b)
    (hx : ‖q t j-q t i‖ < 1/v^2) (hy : ‖q t a-q t i‖ ≤ G/v^2/2)
    (hz : ‖q t b-q t i‖ ≤ G/v^2/2) :
    Crossed hm G v q u t := by
  obtain ⟨f,rfl,rfl,rfl⟩ := order_triple p hij hia hja
  have hh : 1/v^2 ≤ G/v^2/2 := by
    rw [div_right_comm G]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have he := hx.le.trans hh
  exact ⟨f,⟨Or.inl hx.le,he.trans (half_le_self (by linarith [norm_nonneg (q t (f 1)-q t (f 0))]))⟩,
    triple_offset hm f q u t he hy,fourth_center hm f q u t hib hjb hab he hy hz⟩

end TruthMines.FiveBody
