module

public import TruthMines.Results.FiveBody.History

/-!
# Reversing the trajectory at a slab time
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

lemma spin_neg_right (x y : Space) : spin x (-y) = -spin x y := by
  simpa using spin_smul_right (-1) x y

lemma aimed_reverse {X u p : Space} {lam J : ℝ} :
    aimed X (-u) (-p) lam J ↔ aimed X u p lam J := by
  rw [aimed,aimed,smul_neg,spin_neg_right,spin_neg_right,neg_sub_neg, norm_sub_rev]

lemma PairMass.center_neg (m : PairMass) (q₁ q₂ : Space) :
    m.center (-q₁) (-q₂) = -m.center q₁ q₂ := by
  unfold center
  module

namespace System

def reverse (X : System) (T : ℝ) : System :=
  ⟨X.first.reverse T,X.second.reverse T,X.third.reverse T,X.left.reverse T,X.right.reverse T⟩

variable {X : System} {m : Masses} {T t : ℝ}

lemma Newton.reverse (h : X.Newton m (T-t)) : (X.reverse T).Newton m t :=
  ⟨h.q₁.reverse,h.q₂.reverse,h.q₃.reverse,h.q₄.reverse,h.q₅.reverse,
    h.u₁.reverse,h.u₂.reverse,h.u₃.reverse,h.u₄.reverse,h.u₅.reverse⟩

lemma reverse_newton (h : ∀ t ∈ Icc 0 T, X.Newton m t) :
    ∀ t ∈ Icc 0 T, (X.reverse T).Newton m t :=
  fun t ht => (h (T-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩).reverse

lemma reverse_energy (X : System) (m : Masses) (T t : ℝ) :
    (X.reverse T).energy m t = X.energy m (T-t) := by
  simp only [energy,x,Motion.sub_q,Motion.sub_u,reverse,Motion.reverse,PairMass.energy,
    neg_sub_neg,norm_sub_rev (X.first.u _) (X.second.u _)]

lemma reverse_outer (X : System) (T t : ℝ) :
    ‖(X.reverse T).out.orbitSpin t‖ = ‖X.out.orbitSpin (T-t)‖ := by
  simp only [Motion.orbitSpin,out,Motion.sub_q,Motion.sub_u,reverse,Motion.reverse,
    show -X.right.u (T-t) - -X.left.u (T-t) = -(X.right.u (T-t) - X.left.u (T-t)) by abel,
    spin_neg_right,norm_neg]

lemma reverse_momentum (X : System) (m : Masses) (T t : ℝ) :
    (X.reverse T).momentum m t = -X.momentum m (T-t) := by
  simp only [momentum,y,binary,Motion.bary,Motion.sub_u,reverse,Motion.reverse,
    PairMass.center_neg]
  module

lemma reverse_targeted (X : System) (m : Masses) (T J : ℝ) (Z : Motion) :
    (X.reverse T).targeted m (Z.reverse T) J ↔
      ∃ lam ∈ ({1/m.pair.total,-(1/m.third)} : Set ℝ),
        aimed ((Z-X.cluster m).q T) ((Z-X.cluster m).u T) (X.momentum m T) lam (J/|lam|) := by
  unfold targeted
  rw [reverse_momentum, sub_zero]
  have hq : (Z.reverse T - (X.reverse T).cluster m).q 0 = (Z-X.cluster m).q T := by
    simp only [Motion.sub_q,cluster,binary,Motion.bary,reverse,Motion.reverse,sub_zero]
  have hu : (Z.reverse T - (X.reverse T).cluster m).u 0 = -(Z-X.cluster m).u T := by
    simp only [Motion.sub_u,cluster,binary,Motion.bary,reverse,Motion.reverse,sub_zero,
      PairMass.center_neg]
    abel
  simp only [hq,hu,aimed_reverse]

end System
end TruthMines.FiveBody
