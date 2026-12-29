module

public import TruthMines.Results.FiveBody.MatchedPair

/-!
# Choosing the second binary, if present, with the primary pair fixed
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

def Primary (p : Fin 5 ≃ ι) (G v : ℝ) (x : Config ι) :=
  Matched v x (p 0) (p 1) ∧ ‖x (p 1)-x (p 0)‖ ≤ G/v^2

def Second (p : Fin 5 ≃ ι) (v : ℝ) (x : Config ι) :=
  Alone (1/v^2) x (p 2) ∧ ‖x (p 4)-x (p 3)‖ ≤ 1/v^2

variable [DecidableEq ι]

lemma Sample.primary (s : Sample hm A B U E v q u t) (hn : MatchedCap hm B U G N)
    (ha : Primary p G v (q t)) :
    let m := labelMasses M hm p
    let X := labeled q u p
    ‖(X.binary m).u t‖ ≤ U*v ∧ Core X m t (N/v^2) (N/v) := by
  have hh := s.matched_pair hn (p.injective.ne (by decide)) ha.1 ha.2
  have he := (div_le_div_of_nonneg_right hn.ceiling (sq_nonneg v))
  exact ⟨hh.1,bounded_core s.positive (zero_lt_one.trans_le (hn.base.trans hn.ceiling))
    ((le_div_iff₀ (sq_pos_of_pos s.positive)).mp (ha.2.trans he)) hh.2⟩

lemma Sample.secondary (s : Sample hm A B U E v q u t) (hn : MatchedCap hm B U G N)
    (ha : Second p v (q t)) :
    let m := labelMasses M hm p
    let X := labeled q u p
    ‖m.outer.center (X.left.u t) (X.right.u t)‖ ≤ U*v ∧ OtherCore X m t N v := by
  have hh := s.matched_pair hn (p.injective.ne (by decide : (3:Fin 5) ≠ 4))
    (Or.inl ha.2) (ha.2.trans (div_le_div_of_nonneg_right hn.base (sq_nonneg v)))
  exact ⟨hh.1,norm_pos_iff.mpr (sub_ne_zero.mpr (s.guard.free.ne
    (p.injective.ne (by decide : (4:Fin 5) ≠ 3)))),
    ((le_div_iff₀' (sq_pos_of_pos s.positive)).mp ha.2).trans (hn.base.trans hn.ceiling),
    (mul_comm _ _).le.trans hh.2⟩

lemma Sample.classify (s : Sample hm A B U E v q u t) (hn : MatchedCap hm B U G N)
    (ha : Primary p G v (q t)) :
    (labeled q u p).Speeds (labelMasses M hm p) (U*v) t ∨
    ∃ f : Fin 5 ≃ ι, f 0 = p 0 ∧ f 1 = p 1 ∧ Second f v (q t) := by
  have hij := p.injective.ne (by decide : (0:Fin 5) ≠ 1)
  by_cases hh : ∃ a b, p 0 ≠ a ∧ p 1 ≠ a ∧ p 0 ≠ b ∧ p 1 ≠ b ∧ a ≠ b ∧
      ‖q t b-q t a‖ < 1/v^2
  · obtain ⟨a,b,ha₀,ha₁,hb₀,hb₁,hab,he⟩ := hh
    obtain ⟨f,h₀,h₁,rfl,rfl⟩ := order_disjoint p hij ha₀ ha₁ hb₀ hb₁ hab
    have hc : Matched v (q t) (f 0) (f 1) := by rw [h₀,h₁]; exact ha.1
    have h₁' := hc.far s.guard (f.injective.ne (by decide))
      (f.injective.ne (by decide : (0:Fin 5) ≠ 2)) (f.injective.ne (by decide))
    have h₂' := s.guard.others_far hab he.le (f.injective.ne (by decide : (3:Fin 5) ≠ 2))
      (f.injective.ne (by decide))
    refine Or.inr ⟨f,h₀,h₁,?_,he.le⟩
    intro a hne
    obtain ⟨j,rfl⟩ := f.surjective a
    rw [norm_sub_rev]
    fin_cases j
    · exact h₁'.1
    · exact h₁'.2
    · exact (hne rfl).elim
    · exact h₂'.1
    · exact h₂'.2
  · have hs (a : ι) (h₀ : p 0 ≠ a) (h₁ : p 1 ≠ a) : ‖u t a‖ ≤ U*v := by
      apply s.velocity.single s.guard
      intro b hab
      by_cases h : p 0 = b
      · rw [← h,norm_sub_rev]; exact (ha.1.far s.guard hij h₀ h₁).1
      by_cases h' : p 1 = b
      · rw [← h',norm_sub_rev]; exact (ha.1.far s.guard hij h₀ h₁).2
      exact le_of_not_gt fun he => hh ⟨a,b,h₀,h₁,h,h',hab,he⟩
    exact Or.inl ⟨(s.primary hn ha).1,hs _ (p.injective.ne (by decide)) (p.injective.ne (by decide)),
      hs _ (p.injective.ne (by decide)) (p.injective.ne (by decide)),
      hs _ (p.injective.ne (by decide)) (p.injective.ne (by decide))⟩

end TruthMines.FiveBody
