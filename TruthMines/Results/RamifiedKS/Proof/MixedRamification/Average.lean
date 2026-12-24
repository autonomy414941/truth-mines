module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.RationalPairing

/-!
# Simultaneous conformality by a finite average

Adjoin one anticommuting generator at a time. At each step the old
similarities are preserved and rationality is unchanged.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open Module
open scoped TensorProduct

variable {X Y V : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup V] [Module ℚ V] {q : QuadraticForm ℚ V}

variable {g : Pairing X}

def blend (g : Pairing X) (A : Module.End ℝ (Tangent X)) (c : ℝ) : Pairing X :=
  g + c • g.compl₁₂ A A

theorem blend_apply (A : Module.End ℝ (Tangent X)) (c : ℝ) (u v : Tangent X) :
    blend g A c u v = g u v + c * g (A u) (A v) := rfl

theorem MetricForm.blend {A : Module.End ℝ (Tangent X)} {c : ℚ}
    (hg : MetricForm g) (ha : RatEnd A) (hc : 0 < c) :
    MetricForm (blend g A (c : ℝ)) := by
  constructor
  · intro u v hu hv
    obtain ⟨a,he⟩ := hg.rat u v hu hv
    obtain ⟨b,hf⟩ := hg.rat _ _ (ha u hu) (ha v hv)
    exact ⟨a+c*b,by simp only [blend_apply,he,hf,Rat.cast_add,Rat.cast_mul]⟩
  · intro u v
    rw [blend_apply,blend_apply,hg.symm u v,hg.symm (A u) (A v)]
  · intro u hu
    rw [blend_apply]
    exact add_pos_of_pos_of_nonneg (hg.pos _ hu)
      (mul_nonneg (by exact_mod_cast hc.le) (hg.nonneg _))

def Conformal (g : Pairing X) (A : Module.End ℝ (Tangent X)) (d : ℝ) :=
  ∀ u v, g (A u) (A v) = d * g u v

theorem conformal_blend (A : Module.End ℝ (Tangent X)) (d : ℝ) (hd : d ≠ 0)
    (ha : ∀ u, A (A u) = d • u) :
    Conformal (blend g A |d|⁻¹) A |d| := by
  intro u v
  simp only [blend_apply,ha,map_smul,LinearMap.smul_apply,smul_eq_mul]
  have he : |d|⁻¹ * (d * (d * g u v)) = |d| * g u v := by
    rw [← mul_assoc d,← sq,← sq_abs d,sq,mul_assoc |d|,inv_mul_cancel_left₀
      (abs_ne_zero.mpr hd)]
  rw [he,mul_add |d|,← mul_assoc |d|,mul_inv_cancel₀ (abs_ne_zero.mpr hd),one_mul,add_comm]

theorem conformal_blend_other {A B : Module.End ℝ (Tangent X)} {c d : ℝ}
    (hb : Conformal g B d) (he : ∀ u, A (B u) = -(B (A u))) :
    Conformal (blend g A c) B d := by
  intro u v
  simp only [blend_apply,he,map_neg,LinearMap.neg_apply,neg_neg]
  rw [hb,hb]
  ring

theorem metric_conformal [FiniteDimensional ℚ X] {ι : Type} [Fintype ι]
    (A : ι → Module.End ℝ (Tangent X)) (d : ι → ℚ)
    (ha : ∀ i, RatEnd (A i)) (hd : ∀ i, d i ≠ 0)
    (hs : ∀ i u, A i (A i u) = (d i : ℝ) • u)
    (ho : ∀ i j, i ≠ j → ∀ u, A i (A j u) = -(A j (A i u))) :
    ∃ g : Pairing X, MetricForm g ∧ ∀ i, Conformal g (A i) |(d i : ℝ)| := by
  classical
  suffices ∀ s : Finset ι, ∃ g : Pairing X, MetricForm g ∧
      ∀ i ∈ s, Conformal g (A i) |(d i : ℝ)| by
    obtain ⟨g,hg,h⟩ := this Finset.univ
    exact ⟨g,hg,fun i => h i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨g,hg⟩ := metric_exists (X := X)
    exact ⟨g,hg,by simp⟩
  | insert i s hi ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨blend g (A i) |(d i : ℝ)|⁻¹,?_,?_⟩
    · simpa only [Rat.cast_inv,Rat.cast_abs] using
        hg.blend (ha i) (inv_pos.mpr (abs_pos.mpr (hd i)))
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact conformal_blend _ _ (by exact_mod_cast hd _) (hs _)
    · exact conformal_blend_other (h j hj) (ho i j (by rintro rfl; contradiction))

end KS

end

end TruthMines.MixedRamification
