module

public import TruthMines.Results.FesenkoCentralZeros.Statement.Sections
public import TruthMines.Results.FesenkoCentralZeros.Independence
public import TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwistPoints

/-!
# Counting actual quadratic points on a rational elliptic curve
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.EllipticArithmetic
open QuadraticTwist

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [IsGalois ℚ K]
  {ι : Type*} [Fintype ι] {A B C : ℤ}

omit [DecidableEq K] [IsGalois ℚ K] in
private theorem signs {z : K} {t : ℤ} (hz : z^2 = (t : K)) (σ : K ≃ₐ[ℚ] K) :
    σ z = z ∨ σ z = -z :=
  eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [← map_pow, hz, map_intCast])

omit [DecidableEq K] in
private theorem separate {x y : K} {u v : ℤ} (hx : x^2 = (u : K)) (hy : y^2 = (v : K))
    (h : ¬IsSquare ((u : ℚ) * v)) : ∃ σ : K ≃ₐ[ℚ] K, σ (x*y) ≠ x*y := by
  by_contra! hall
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (x*y)).mpr hall
  apply h
  refine ⟨a, (algebraMap ℚ K).injective ?_⟩
  rw [map_mul, map_mul, ha, ← sq, mul_pow, hx, hy, map_intCast, map_intCast]

variable [W : (curve A B C).IsElliptic]

omit [DecidableEq K] [IsGalois ℚ K] in
private theorem on_curve {a b : ℤ} {z : K} (hb : b ≠ 0) (hz : z^2 = (radicand A B C a b : K)) :
    ((curve A B C).baseChange K).toAffine.Nonsingular (a/b) (z/(b : K)^2) := by
  rw [← equation_iff_nonsingular, equation_iff]
  have hb' : (b : K) ≠ 0 := by exact_mod_cast hb
  simp [curve, WeierstrassCurve.baseChange, div_pow, hz, radicand, binary]
  field_simp

/-- Independent rational abscissae up to the torsion cost.
The dependence on K enters only through the square tests and Galois descent. -/
theorem count_quadratic (a b : ι → ℤ) (hb : ∀ i, b i ≠ 0)
    (hs : ∀ i, IsSquare (radicand A B C (a i) (b i) : K))
    (hd : ∀ i j, i ≠ j →
      ¬IsSquare ((radicand A B C (a i) (b i) : ℚ) * radicand A B C (a j) (b j))) :
    Fintype.card ι ≤ Module.finrank ℤ ((curve A B C).baseChange K).toAffine.Point +
      torsionSize ((curve A B C).baseChange K) := by
  have root (i : ι) : ∃ z : K, z^2 = (radicand A B C (a i) (b i) : K) := by
    obtain ⟨z, hz⟩ := hs i
    exact ⟨z, by rw [sq, ← hz]⟩
  choose z hz using root
  let P : ι → ((curve A B C).baseChange K).toAffine.Point :=
    fun i ↦ Point.some _ _ (on_curve (hb i) (hz i))
  have hsep (i j : ι) (h : i ≠ j) := separate (hz i) (hz j) (hd i j h)
  have hinj : Function.Injective P := by
    intro i j h
    by_contra hij
    obtain ⟨σ, hσ⟩ := hsep i j hij
    have hy := (Point.some.inj h).2
    change z i / (b i : K)^2 = z j / (b j : K)^2 at hy
    have hb' (k : ι) : (b k : K) ≠ 0 := by exact_mod_cast hb k
    have hv : z i * z j = ((radicand A B C (a j) (b j) : K) * (b i : K)^2) / (b j : K)^2 := by
      rw [← hz]
      field_simp [hb'] at hy ⊢
      linear_combination z j * hy
    exact hσ (by rw [hv]; simp)
  have _ : Finite (AddCommGroup.torsion ((curve A B C).baseChange K).toAffine.Point) :=
    WeierstrassCurve.Affine.finite_torsion
  refine count_eigenpoints P hinj ?_
  intro i j hij
  obtain ⟨σ, hσ⟩ := hsep i j hij
  let e : ι → ℤ := fun k ↦ if σ (z k) = z k then 1 else -1
  refine ⟨pointAut (curve A B C) σ, e, ?_, ?_⟩
  · intro he
    apply hσ
    rw [map_mul]
    unfold e at he
    split_ifs at he with hi hj hj
    · rw [hi, hj]
    · rw [(signs (hz i) σ).resolve_left hi, (signs (hz j) σ).resolve_left hj, neg_mul_neg]
  · intro k
    dsimp only [e]
    split_ifs with h
    · simp only [one_zsmul, P, pointAut, Point.map_some,
        AlgEquiv.coe_toAlgHom, map_div₀, map_pow, map_intCast, h]
    · simp only [neg_one_zsmul, P, pointAut, Point.map_some, Point.neg_some, Point.some.injEq,
        AlgEquiv.coe_toAlgHom, map_div₀, map_pow, map_intCast, (signs (hz k) σ).resolve_left h]
      simp [curve, WeierstrassCurve.baseChange, Affine.negY, neg_div]

end TruthMines.Results.FesenkoCentralZeros
