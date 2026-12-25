module

public import TruthMines.Results.KorenblumKernelInequalities.Variation
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-!
# Two operations on rational Stieltjes functions

Diagonalizing a positive rank-one update adds a multiple of z to the
reciprocal. Inverting the argument gives the corresponding operation
for a constant. No assumption on the spacing of the poles is needed.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TruthMines.Results.KorenblumKernelInequalities

open Matrix

def Stieltjes (f : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s v : ι → ℝ), (∀ i, 0 < s i) ∧
    ∀ z : ℝ, 0 < z → f z = ∑ i, (v i)^2 / (1 + s i * z)

namespace Stieltjes

variable {f g : ℝ → ℝ} {a : ℝ}

lemma nonneg (hf : Stieltjes f) {z : ℝ} (hz : 0 < z) : 0 ≤ f z := by
  obtain ⟨ι, _, s, v, hs, h⟩ := hf
  rw [h z hz]
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by have := hs i; positivity)

lemma atom (ha : 0 < a) : Stieltjes (fun z => 1 / (1 + a*z)) := by
  exact ⟨Unit, inferInstance, fun _ => a, fun _ => 1, fun _ => ha, fun z _ => by simp⟩

lemma scale (hf : Stieltjes f) (ha : 0 ≤ a) : Stieltjes (fun z => a * f z) := by
  obtain ⟨ι, _, s, v, hs, h⟩ := hf
  refine ⟨ι, inferInstance, s, fun i => √a * v i, hs, fun z hz => ?_⟩
  dsimp only
  rw [h z hz, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, Real.sq_sqrt ha, mul_div_assoc]

lemma add (hf : Stieltjes f) (hg : Stieltjes g) : Stieltjes (fun z => f z + g z) := by
  obtain ⟨ι, _, s, v, hs, h⟩ := hf
  obtain ⟨κ, _, t, w, ht, k⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim s t, Sum.elim v w, ?_, fun z hz => ?_⟩
  · rintro (i|i)
    · exact hs i
    · exact ht i
  · dsimp only
    rw [h z hz, k z hz, Fintype.sum_sum_type]
    rfl

private lemma parseval {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (v w : ι → ℝ) :
    ∑ i, ((b i).ofLp ⬝ᵥ v) * ((b i).ofLp ⬝ᵥ w) = v ⬝ᵥ w := by
  have e := b.sum_inner_mul_inner (WithLp.toLp 2 v) (WithLp.toLp 2 w)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at e
  simp_rw [dotProduct_comm w] at e
  exact e

lemma series_linear (hf : Stieltjes f) (ha : 0 ≤ a) :
    Stieltjes (fun z => f z / (1 + a*z*f z)) := by
  classical
  have hn {x : ℝ} (hx : 0 < x) := hf.nonneg hx
  obtain ⟨ι, _, s, v, hs, h⟩ := hf
  let A := diagonal s + a • vecMulVec v v
  have hv : (vecMulVec v v).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star v
  have hA : A.PosDef := (PosDef.diagonal hs).add_posSemidef (hv.smul ha)
  let E := hA.isHermitian
  let b := E.eigenvectorBasis
  refine ⟨ι, inferInstance, E.eigenvalues, fun i => (b i).ofLp ⬝ᵥ v, hA.eigenvalues_pos,
    fun z hz => ?_⟩
  let w := fun i => v i / (1 + s i * z)
  have hw : v ⬝ᵥ w = f z := by
    rw [h z hz]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w]
    ring
  have eq : w + z • (A *ᵥ w) = (1 + a*z*f z) • v := by
    dsimp [A]
    rw [add_mulVec, smul_mulVec, vecMulVec_mulVec, hw]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, op_smul_eq_mul]
    dsimp [w]
    have := hs i
    field_simp
    ring
  have hnb := hn hz
  dsimp only
  rw [← hw, ← parseval b, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hproj := congrArg (fun y => (b i).ofLp ⬝ᵥ y) eq
  dsimp only at hproj
  have he : (b i).ofLp ᵥ* A = E.eigenvalues i • (b i).ofLp := by
    rw [← mulVec_transpose, E.isSymm.eq]
    exact E.mulVec_eigenvectorBasis i
  rw [dotProduct_add, dotProduct_smul, dotProduct_mulVec, he, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hproj
  have hp : 0 < E.eigenvalues i := hA.eigenvalues_pos i
  rw [parseval, hw]
  field_simp
  linear_combination ((b i).ofLp ⬝ᵥ v) * hproj

lemma invert (hf : Stieltjes f) : Stieltjes (fun z => f z⁻¹ / z) := by
  obtain ⟨ι, _, s, v, hs, h⟩ := hf
  refine ⟨ι, inferInstance, fun i => (s i)⁻¹, fun i => v i / √(s i),
    fun i => inv_pos.mpr (hs i), fun z hz => ?_⟩
  dsimp only
  rw [h _ (inv_pos.mpr hz), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have := hs i
  rw [div_pow, Real.sq_sqrt this.le]
  field_simp
  ring

lemma series_const (hf : Stieltjes f) (ha : 0 ≤ a) :
    Stieltjes (fun z => f z / (1 + a*f z)) := by
  obtain ⟨ι, _, s, v, hs, h⟩ := (hf.invert.series_linear ha).invert
  refine ⟨ι, inferInstance, s, v, hs, fun z hz => ?_⟩
  rw [← h z hz]
  dsimp only
  rw [inv_inv, div_inv_eq_mul, mul_assoc a, mul_comm (f z) z, inv_mul_cancel_left₀ hz.ne']
  field_simp

/-- Addition of an affine term to a scaled reciprocal. -/
lemma series (hf : Stieltjes f) {b r : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Stieltjes (fun z => f z / (r + (a + b*z) * f z)) := by
  obtain ⟨ι, _, s, v, hs, h⟩ :=
    (((hf.scale (inv_nonneg.mpr hr.le)).series_const ha).series_linear hb)
  refine ⟨ι, inferInstance, s, v, hs, fun z hz => ?_⟩
  rw [← h z hz]
  dsimp only
  have := hf.nonneg hz
  field_simp
  ring

end Stieltjes

end TruthMines.Results.KorenblumKernelInequalities
