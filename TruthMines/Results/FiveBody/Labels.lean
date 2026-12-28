module

public import TruthMines.Results.FiveBody.NewtonOccupation
public import TruthMines.Results.FiveBody.System

/-!
# Relabeling an arbitrary regular trajectory

Any ordering of the five labels chooses the two members of a binary,
a messenger, and the two outer singles. The acceleration formulas in
that order follow from the same full configuration-space force.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i) (e : Fin 5 ≃ ι)

def labelMasses (w : ι → ℝ) (hw : ∀ i, 0 < w i) (r : Fin 5 ≃ ι) : Masses :=
  ⟨⟨w (r 0),w (r 1),hw _,hw _⟩,w (r 2),hw _,⟨w (r 3),w (r 4),hw _,hw _⟩⟩

def particle (q u : ℝ → Config ι) (i : ι) : Motion :=
  ⟨fun t => q t i,fun t => u t i⟩

def labeled (q u : ℝ → Config ι) (r : Fin 5 ≃ ι) : System :=
  ⟨particle q u (r 0),particle q u (r 1),particle q u (r 2),
    particle q u (r 3),particle q u (r 4)⟩

variable {q u : ℝ → Config ι} {I : Set ℝ} {t : ℝ}

lemma Regular.moves (h : Regular m q u I) (ht : t ∈ I) (i : ι) :
    (particle q u i).Moves t := hasDerivAt_pi.mp (h.position t ht) i

lemma grav_zero : grav 0 = 0 := by simp [grav]

include hm in
theorem Regular.newton (h : Regular m q u I) (ht : t ∈ I) :
    (labeled q u e).Newton (labelMasses m hm e) t := by
  refine ⟨h.moves ht _,h.moves ht _,h.moves ht _,h.moves ht _,h.moves ht _,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [labeled,labelMasses,Masses.external,Masses.internal,System.thirdForce,
      System.external,System.internal,field,Fin.sum_univ_succ,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    apply HasDerivAt.congr_deriv (hasDerivAt_pi.mp (h.velocity t ht) _)
    unfold force field
    rw [← e.sum_comp]
    simp [Fin.sum_univ_succ,particle,grav_zero]
  all_goals abel

lemma Regular.binary_ne (h : Regular m q u I) (ht : t ∈ I) :
    (labeled q u e).x.q t ≠ 0 :=
  sub_ne_zero.mpr ((h.free t ht).ne (e.injective.ne (by decide : (1:Fin 5) ≠ 0)))

end TruthMines.FiveBody
