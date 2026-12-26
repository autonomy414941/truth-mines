module

public import TruthMines.Results.SubWeyl.IdealCharacter
public import TruthMines.Results.SubWeyl.Identify

/-!
# From lattice points to all nonzero integral ideals

Split the fundamental strip by sign, then use the unique positive
generator in it. The factor of two disappears under the sign split.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.DiscEight

open Filter Topology Real Set

def coords (z : R) : Points := (z.re,z.im)

theorem coords_inj : Function.Injective coords := fun _ _ h =>
  QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem coords_first (z : R) : line √2 (coords z) = x₁ z := rfl
theorem coords_second (z : R) : line (-√2) (coords z) = x₂ z := by
  change (z.re:ℝ) + (-√2)*z.im = _
  rw [x₂,neg_mul,sub_eq_add_neg]

def positiveHalf := {z : Points | 0 < line √2 z}

def halfTerm (j : ℤ) (s : ℂ) := positiveHalf.indicator (stripTerm √2 u₀ j s)

theorem strip_parts (j : ℤ) (s : ℂ) (z : Points) :
    stripTerm √2 u₀ j s z = halfTerm j s z + halfTerm j s (-z) := by
  have he : stripTerm √2 u₀ j s (-z) = stripTerm √2 u₀ j s z := by
    have h₁ : (↑(-z).1:ℝ) + √2*(-z).2 = -((z.1:ℝ) + √2*z.2) := by simp; ring
    have h₂ : (↑(-z).1:ℝ) - √2*(-z).2 = -((z.1:ℝ) - √2*z.2) := by simp; ring
    simp only [stripTerm,h₁,h₂,absPower,abs_neg]
  unfold halfTerm
  rcases lt_trichotomy 0 (line √2 z) with h|h|h
  · rw [Set.indicator_of_mem (show z ∈ positiveHalf from h),
      Set.indicator_of_notMem (by simp [positiveHalf,h.le] : -z ∉ positiveHalf),add_zero]
  · have ht : stripTerm √2 u₀ j s z = 0 := by
      have hf : |(z.1:ℝ) + √2*z.2| < u₀⁻¹ :=
        (show |line √2 z| < u₀⁻¹ by rw [← h,abs_zero]; exact inv_pos.mpr unit_pos)
      simp [stripTerm,hf.not_ge]
    simp [Set.indicator,he,ht]
  · rw [Set.indicator_of_notMem (show z ∉ positiveHalf from h.le.not_gt),
      Set.indicator_of_mem (by simp [positiveHalf,h] : -z ∈ positiveHalf),he,zero_add]

theorem half_series {j : ℤ} {s V : ℂ} (h : HasSum (stripTerm √2 u₀ j s) (2*V)) :
    HasSum (halfTerm j s) V := by
  have hh : Summable (halfTerm j s) := h.summable.indicator positiveHalf
  have hs := hh.hasSum
  have he := hs.add ((Equiv.neg Points).hasSum_iff.mpr hs)
  have hd := h.unique (he.congr_fun (strip_parts j s))
  rw [← two_mul] at hd
  rw [mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) hd]
  exact hs

theorem gen_injective : Function.Injective (coords ∘ gen) := by
  intro I J h
  have he : gen I = gen J := coords_inj h
  exact Subtype.ext (by rw [← gen_span I,← gen_span J,he])

theorem half_off (j : ℤ) (s : ℂ) (z : Points) (hz : z ∉ range (coords ∘ gen)) :
    halfTerm j s z = 0 := by
  unfold halfTerm
  by_cases hp : z ∈ positiveHalf
  · rw [Set.indicator_of_mem hp]
    change 0 < (z.1:ℝ)+√2*z.2 at hp
    have hf : ¬ (u₀⁻¹ ≤ |(z.1:ℝ)+√2*z.2| ∧ |(z.1:ℝ)+√2*z.2| < 1) := by
      rw [abs_of_pos hp]
      intro he
      let w : R := ⟨z.1,z.2⟩
      have hw : Inside w := he
      let I : NonzeroIdeal :=
        ⟨Ideal.span {w},fun h => hw.ne (Ideal.span_singleton_eq_bot.mp h)⟩
      have hg : gen I = w := unique_inside (gen_inside I) hw (gen_span I)
      exact hz ⟨I,congrArg coords hg⟩
    simp [stripTerm,hf]
  · exact Set.indicator_of_notMem hp _

theorem term_value (j : ℤ) (s : ℂ) (I : NonzeroIdeal) :
    idealTerm psi j s I = halfTerm j s (coords (gen I)) := by
  have h := gen_inside I
  have hn := h.ne
  have hh : coords (gen I) ∈ positiveHalf := h.pos
  have he : halfTerm j s (coords (gen I)) =
      absPower (beta u₀ j-s) (x₁ (gen I)) * absPower (-beta u₀ j-s) (x₂ (gen I)) := by
    rw [halfTerm,Set.indicator_of_mem hh]
    have hf : u₀⁻¹ ≤ |x₁ (gen I)| ∧ |x₁ (gen I)| < 1 := by rw [abs_of_pos h.pos]; exact h
    exact ite_eq_left hf
  rw [he,idealTerm,← gen_span I,psi_pow hn,index_real,angle,absPower_mul _
    (abs_pos.mpr (x₁_ne hn)).ne' (abs_pos.mpr (x₂_ne hn)).ne']
  rw [absPower_congr (-s) (abs_abs _),absPower_congr (-s) (abs_abs _),
    sub_eq_add_neg,sub_eq_add_neg,split_power,split_power]
  ring

theorem ideal_series {j : ℤ} {s V : ℂ} (h : HasSum (stripTerm √2 u₀ j s) (2*V)) :
    HasSum (idealTerm psi j s) V :=
  ((gen_injective.hasSum_iff (half_off j s)).mpr (half_series h)).congr_fun (term_value j s)

end TruthMines.Results.SubWeyl.DiscEight
