module

public import TruthMines.Results.FourierTransport.Blocks
public import TruthMines.Results.FourierTransport.Order

/-!
# Geometric separation under concatenation
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold

open TruthMines.Core.Probability.ProbabilityMixtures

namespace Sharp

variable {d : ℕ} {h : ℝ} {b : Fin d → ℝ} {x y : Space d} {P Q : Pair d}

/-- A margin h remains clear along the upper faces. -/
def Fits (x : Space d) (h : ℝ) (b : Fin d → ℝ) :=
  ∀ i, 0 ≤ x i ∧ x i + h ≤ b i

structure Good (P : Pair d) (h : ℝ) (b : Fin d → ℝ) : Prop where
  left : ∀ x ∈ P.l.region, Fits x h b
  right : ∀ x ∈ P.r.region, Fits x h b
  apart : ∀ x ∈ P.l.region, ∀ y ∈ P.r.region, h ≤ dist x y

lemma Good.flip (hP : Good P h b) : Good P.flip h b :=
  ⟨hP.right,hP.left,fun x hx y hy => (hP.apart y hy x hx).trans_eq (dist_comm _ _)⟩

def expand (b : Fin d → ℝ) (i j : Fin d) := if j = i then 2*b j else b j

def step (b : Fin d → ℝ) (i : Fin d) : Space d := EuclideanSpace.single i (b i)

lemma dist_bound (x y : Space d) (i : Fin d) : y i - x i ≤ dist x y := by
  rw [dist_comm,dist_eq_norm]
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y-x) i)

lemma Fits.separate (hx : Fits x h b) (hy : Fits y h b) (i : Fin d) :
    h ≤ dist x (y + step b i) := by
  refine le_trans ?_ (dist_bound _ _ i)
  simp [step]
  linarith [(hx i).2,(hy i).1]

lemma fits_join {X Y : Law d} (hh : 0 ≤ h) (hx : ∀ x ∈ X.region, Fits x h b)
    (hy : ∀ x ∈ Y.region, Fits x h b) (i : Fin d) :
    ∀ x ∈ (join X Y (step b i)).region, Fits x h (expand b i) := by
  intro x hm j
  rcases join_cases hm with ha|⟨y,hb,rfl⟩
  · obtain ⟨hl,hu⟩ := hx x ha j
    refine ⟨hl,?_⟩
    unfold expand
    split <;> linarith
  obtain ⟨hl,hu⟩ := hy y hb j
  by_cases e : j = i
  · subst j
    simp [step,expand]
    constructor <;> linarith
  simpa [step,expand,EuclideanSpace.single,PiLp.single_apply,e] using hy y hb j

lemma Good.attach (hP : Good P h b) (hQ : Good Q h b) (hh : 0 ≤ h) (i : Fin d) :
    Good (Sharp.attach P Q (step b i)) h (expand b i) := by
  refine ⟨fits_join hh hP.left hQ.left i,fits_join hh hP.right hQ.right i,?_⟩
  intro x hx y hy
  rcases join_cases hx with hx|⟨u,hu,rfl⟩ <;> rcases join_cases hy with hy|⟨v,hv,rfl⟩
  · exact hP.apart x hx y hy
  · exact (hP.left x hx).separate (hQ.right v hv) i
  · rw [dist_comm]
    exact (hP.right y hy).separate (hQ.left u hu) i
  · simpa only [dist_add_right] using hQ.apart u hu v hv


lemma Good.mono {c : Fin d → ℝ} (hP : Good P h b) (he : ∀ i, b i ≤ c i) : Good P h c :=
  ⟨fun x hx i => (hP.left x hx i).imp_right (fun hs => hs.trans (he i)),
    fun x hx i => (hP.right x hx i).imp_right (fun hs => hs.trans (he i)), hP.apart⟩

lemma Fits.norm {R : ℝ} (hx : Fits x h (fun _ => R)) (hh : 0 ≤ h) :
    ‖x‖ ≤ √d * R := by
  by_cases hd : d = 0
  · subst d
    rw [Subsingleton.elim x 0]
    simp
  have hR : 0 ≤ R := by obtain ⟨ha,hb⟩ := hx ⟨0,Nat.pos_of_ne_zero hd⟩; linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
  conv_rhs => rw [← Fintype.card_fin d,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_of_nonneg (hx i).1]
  exact pow_le_pow_left₀ (hx i).1 (by linarith [(hx i).2]) _

end Sharp

end TruthMines.FourierTransport
