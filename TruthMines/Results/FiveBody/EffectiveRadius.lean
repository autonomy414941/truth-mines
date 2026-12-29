module

public import TruthMines.Results.FiveBody.EffectiveSpeed

/-!
# Virial radius bound at the effective speed

The mixed moment of the binary splits into its center term and one
bounded internal term, even if its two velocities are arbitrarily large.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

lemma mixed_upper (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι)
    (hs : (labeled q u p).Speeds (labelMasses M hm p) v t)
    (hz : ‖(labeled q u p).x.q t‖ * ‖(labeled q u p).innerMomentum (labelMasses M hm p) t‖ ≤ C) :
    mixed M (q t) (u t) ≤ (labelMasses M hm p).total * (‖q t‖*v) + C := by
  let m := labelMasses M hm p
  let X := labeled q u p
  let z := pack p (q t,u t)
  have he : mixed M (q t) (u t) = fiveTerms mixedTerm m z := (terms_eq hm p mixedTerm (q t,u t)).symm
  have hh (a : ℝ) (ha : 0 < a) (b : PairPhase) (hq : ‖b.1‖ ≤ ‖q t‖)
      (hu : ‖b.2‖ ≤ v) : mixedTerm a b ≤ a*(‖q t‖*v) :=
    mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
      (mul_le_mul hq hu (norm_nonneg _) (norm_nonneg _))) ha.le
  have hb := hh _ m.pair.total_pos (m.pair.combine z.1.1 z.1.2)
    (m.pair.center_norm (norm_le_pi_norm _ (p 0)) (norm_le_pi_norm _ (p 1))) hs.first
  have hc := hh _ m.positive z.2.1 (norm_le_pi_norm _ (p 2)) hs.third
  have hd := hh _ m.outer.ha z.2.2.1 (norm_le_pi_norm _ (p 3)) hs.left
  have hf := hh _ m.outer.hb z.2.2.2 (norm_le_pi_norm _ (p 4)) hs.right
  have hg : relativeMixed m.pair (m.pair.relative z.1.1 z.1.2) ≤ C :=
    (real_inner_le_norm _ _).trans hz
  rw [he,fiveTerms,mixed_rule m.pair]
  change _ ≤ (m.pair.total + m.third + (m.outer.a+m.outer.b)) * _ + C
  linarith only [hb,hc,hd,hf,hg]

lemma inertia_max (hm : ∀ i, 0 < M i) (i : ι) (z : Config ι) :
    ∃ j, M j * ‖z‖^2 ≤ inertia M z := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z j‖) ⟨i,Finset.mem_univ _⟩
  have he : ‖z‖ ≤ ‖z j‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
    hj a (Finset.mem_univ a)
  exact ⟨j,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) (hm j).le).trans
    (Finset.single_le_sum (f := fun a => M a * ‖z a‖^2)
      (fun a _ => mul_nonneg (hm a).le (sq_nonneg _)) (Finset.mem_univ j))⟩

def RadiusCap (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E C F : ℝ) :=
  2 ≤ F ∧ ∀ i,
    2*(E + 2*E*((labelMasses M hm p).total+C) + 2*E^2*E)/M i ≤ F

lemma radius_cap_eventually (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E C : ℝ) :
    ∀ᶠ F in atTop, RadiusCap hm p E C F :=
  (eventually_ge_atTop _).and (eventually_all.mpr fun _ => eventually_ge_atTop _)

lemma effective_radius (h : RadiusCap hm p E C F)
    (hz : Box M E (q 0,u 0)) (hr : Regular M q u (Icc 0 T)) (ht : t ∈ Icc 0 T) (he : T ≤ E)
    (hv : 1 ≤ v) (hs : (labeled q u p).Speeds (labelMasses M hm p) v t)
    (hx : ‖(labeled q u p).x.q t‖ * ‖(labeled q u p).innerMomentum (labelMasses M hm p) t‖ ≤ C) :
    2*‖q t‖ ≤ F*v := by
  let m := labelMasses M hm p
  let R := ‖q t‖
  have hf := h.1
  rcases le_total R 1 with hR|hR
  · exact mul_le_mul hf (hR.trans hv) (norm_nonneg _) (by linarith)
  have hc := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hx
  have h₀ := ht.1
  have hu := ht.2.trans he
  have hE := h₀.trans hu
  have hm' := m.total_pos
  have hv' : 0 < v := by linarith
  have hp := one_le_mul_of_one_le_of_one_le hR hv
  have hg : mixed M (q t) (u t) ≤ (m.total+C)*(R*v) := by
    rw [add_mul]
    exact (mixed_upper hm p hs hx).trans (add_le_add le_rfl (le_mul_of_one_le_right hc hp))
  obtain ⟨i,hi⟩ := inertia_max hm (p 0) (q t)
  have ha : M i*R^2 ≤ (E + 2*E*(m.total+C) + 2*E^2*E)*(R*v) := by
    apply (hi.trans (hr.virial hm ht)).trans
    rw [add_mul,add_mul, mul_assoc (2*E) (m.total+C)]
    exact add_le_add (add_le_add (hz.radius.trans (le_mul_of_one_le_right hE hp))
      (mul_le_mul_of_nonneg_left hg (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))))
      (le_trans (by gcongr; exact hz.energy) (le_mul_of_one_le_right (by positivity) hp))
  apply le_of_mul_le_mul_left _ (mul_pos (hm i) (zero_lt_one.trans_le hR))
  have hb := mul_le_mul_of_nonneg_right ((div_le_iff₀ (hm i)).mp (h.2 i))
    (zero_le_one.trans hp)
  change M i*R*(2*R) ≤ M i*R*(F*v)
  linarith only [ha,hb]

end TruthMines.FiveBody
