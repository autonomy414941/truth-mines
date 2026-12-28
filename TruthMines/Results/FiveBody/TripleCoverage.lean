module

public import TruthMines.Results.FiveBody.TripleChoice

/-!
# Coverage of the entire triple-stop test

In the residual case the spin bound suppresses all fast charges.
Reordering the three labels does not change this bound.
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

lemma triple_spin_small {X : System} {m : Masses}
    (hv : 0 < v) (hx : Core X m t (N/v^2) (N/v))
    (hy : ‖(X.y m).q t‖ ≤ G/v^2) (hp : ‖X.momentum m t‖ ≤ N*v) :
    ‖X.rotation m t‖ ≤ (N+G*N)/v := by
  refine (X.rotation_le m t).trans ((add_le_add hx.product
    (mul_le_mul hy hp (norm_nonneg _) ((norm_nonneg _).trans hy))).trans_eq ?_)
  field_simp

omit [Fintype ι] in
lemma triple_residual {r : Fin 3 ≃ Fin 3}
    (h : Large F k) (hc : 0 < C) (hK : N+G*N ≤ K) (hK' : 4*C*(N+G*N) ≤ K)
    (hi : let m := labelMasses M hm (reorder p r)
          let X := labeled q u (reorder p r)
          HitsInterior X m (k^800) t ∧ ‖X.rotation m t‖ ≤ k^7/2 ∧
          ‖X.rotation m t‖ ≤ (N+G*N)/k^2000) (a g : ENNReal) :
    Covered hm p q u (k^800) C K (k^1500) (k^7) (k^2000) t a g := by
  dsimp only [HitsInterior] at hi
  rw [re_size,re_gap,re_rotation] at hi
  obtain ⟨hl,hu,hs⟩ := hi
  have hk := h.kpos
  have hv := pow_pos hk 2000
  have he := (le_div_iff₀ hv).mp hs
  have hn := (mul_nonneg (norm_nonneg _) hv.le).trans he
  refine Or.inr ⟨⟨hl,hu,fun _ _ _ => ?_⟩,Or.inl ?_⟩
  · exact hs.trans ((div_le_div_of_nonneg_left hn (pow_pos hk 1500)
      (h.power (by decide))).trans (div_le_div_of_nonneg_right hK (by positivity)))
  · linarith only [mul_le_mul_of_nonneg_left he hc.le,hK']

lemma triple_size (hg : 2*(2*A+6) ≤ G) (v : ℝ) : enlarged A v ≤ G/v^2/2 := by
  rw [enlarged,← mul_div_assoc,← add_div,div_right_comm G]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

variable [DecidableEq ι] {n : ℕ}

theorem Sample.triple_covered (s : Sample hm A B U E ((scale n)^2000) q u t)
    (h : Large F (scale n)) (hn : MatchedCap hm B U G N) (hf : DirectCap hm E U G N F)
    (hg : 2*(2*A+6) ≤ G) (hc : 0 < C) (hK : N+G*N ≤ K) (hK' : 4*C*(N+G*N) ≤ K)
    (hd : diameter (q t) (p 0) (p 1) (p 2) ≤ enlarged A ((scale n)^2000)) :
    Covered hm p q u ((scale n)^800) C K ((scale n)^1500) ((scale n)^7) ((scale n)^2000) t
      (ENNReal.ofReal (1/duration U ((scale n)^2000))) (cost hm F ((scale n)^2000) n (q t,u t)) := by
  let k := scale n
  let v := k^2000
  have hv := s.positive
  have hg' : 2 ≤ G := by linarith [s.param.size]
  have hl : 1/v^2 ≤ G/v^2 := div_le_div_of_nonneg_right hn.base (sq_nonneg _)
  have he : G/v^2 ≤ F := (div_le_self (zero_le_one.trans hn.base)
    (one_le_pow₀ s.unit)).trans (hn.ceiling.trans hf.coefficient)
  have hu := he.trans (h.at_least (by decide : 1 ≤ 3000))
  have hh := ENNReal.ofReal_le_ofReal (direct_time hv s.param.speed hn.base hf.triple)
  rcases triple_choice (u := u) hm hg' (hd.trans (triple_size hg _)) with
    ⟨f,ha,hy,hs⟩|⟨r,ha,hy⟩
  · rcases s.after_direct h hn hf ha hl hu hy with hp|hr
    · exact Or.inl (hh.trans hp.1)
    · have hq := he.trans (h.at_least (by decide : 1 ≤ 800))
      have hu' := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)
      exact (hr.isolated.not_ge (hs.trans (hu'.trans (mul_le_mul_of_nonneg_right
        (by norm_num) (pow_nonneg h.kpos.le _))))).elim
  · rcases s.after_direct h hn hf ha hl hu hy with hp|hr
    · exact Or.inl (hh.trans hp.1)
    · obtain ⟨hi,hl',hw⟩ := s.residual_data h hn hf ha hr
      exact triple_residual (r := r) h hc hK hK'
        ⟨hi,hl',triple_spin_small hv (s.primary hn ha).2 hy hw⟩ _ _

end TruthMines.FiveBody
