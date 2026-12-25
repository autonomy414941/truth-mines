module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.UnitInterval
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory.Stabilization

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UniformSpace.Completion

/-!
# Exterior pushforward, continuous paths, fibers, and gluing of Hilbert C*-modules

This file develops the module-theoretic operations needed for Kasparov's `KK`-group
(Kasparov 1980 / Blackadar Ch. VIII / Jensen–Thomsen Ch. 1–2):

* **σ-unital C*-algebras** `IsSigmaUnital B` (defined as `CountablyGenerated B B`), holding
  automatically for all unital C*-algebras, all separable C*-algebras, and `C(unitInterval, B)`
  when `B` is σ-unital (`isSigmaUnital_continuousMap`).
* **Pushforward** `Pushforward B B' E ψ` (`E ⊗_ψ B'`) along any non-unital `⋆`-homomorphism
  `ψ : B →⋆ₙₐ[ℂ] B'`, preserving completeness, countable generation
  (`countablyGenerated_pushforward` when `IsSigmaUnital B'`), adjointable operators
  (`pushforwardOp`), and compact operators (`pushforwardOp_mem_compact`).
* **Functoriality unitaries**: `pushforwardIdEquiv`, `pushforwardCompEquiv`,
  `pushforwardDirectSumEquiv`, `pushforwardOfEquiv`, `pushforwardCongr`, and
  `pushforwardSubsingleton_of_eq_zero`.
* **Path module** `PathMod B E` and **half-open path module** `HalfOpenPathMod B E` over
  `C(unitInterval, B)`, preserving completeness, countable generation, and carrying continuous
  paths of adjointable and compact operators (`pathOp`, `pathOp_mem_compact`).
* **Surjective fiber evaluation** `fiberMap E t : E → Pushforward (C(unitInterval, B)) B E (evalHom t)`
  for any complete right Hilbert `C(unitInterval, B)`-module `E`, together with the fiber
  isomorphisms `pushforward_pathMod_evalEquiv`, `pushforward_halfOpenPathMod_eval0Equiv`, and
  `subsingleton_pushforward_halfOpenPathMod_eval1`.
* **Gluing** `Glue E₁ E₂ U` of two complete right Hilbert `C(unitInterval, B)`-modules along a
  unitary `U : AdjointableEquiv B (Fiber E₁ 1) (Fiber E₂ 0)`, preserving completeness, countable
  generation, adjointable operators (`glueOp`), and compact operators (`glueOp_mem_compact`).

## References

* G. G. Kasparov, *The operator K-functor and extensions of C*-algebras*, Izv. Akad. Nauk SSSR
  Ser. Mat. 44 (1980), 571–636.
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  Ch. VIII (§§17–18).
* K. K. Jensen and K. Thomsen, *Elements of KK-Theory*, Birkhäuser, 1991, Ch. 1–2.
* E. C. Lance, *Hilbert C*-Modules*, LMS Lecture Note Series 210, Cambridge University Press, 1995.
-/

@[expose] public section

open scoped ComplexOrder NNReal BigOperators TensorProduct

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory

/-! ### σ-unital C*-algebras -/

section SigmaUnital

/-- A C*-algebra `B` is σ-unital if it is countably generated as a right module over itself
(i.e. `span_ℂ { g_n * b | n ∈ ℕ, b ∈ B }` is dense in `B` for some sequence `g : ℕ → B`). -/
class IsSigmaUnital (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] : Prop where
  out : ∃ g : ℕ → B, Dense (Submodule.span ℂ { y : B | ∃ (n : ℕ) (b : B), y = g n * b } : Set B)

instance isSigmaUnital_of_cstarAlgebra {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] : IsSigmaUnital B where
  out := by
    refine ⟨fun _ => (1 : B), ?_⟩
    have htop : Submodule.span ℂ { y : B | ∃ (_ : ℕ) (b : B), y = (1 : B) * b } = ⊤ := by
      ext b
      simp only [Submodule.mem_top, iff_true]
      exact Submodule.subset_span ⟨0, b, (one_mul b).symm⟩
    rw [htop]
    exact dense_univ

lemma isSigmaUnital_of_separableSpace {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [TopologicalSpace.SeparableSpace B] : IsSigmaUnital B where
  out := by
    have : Nonempty B := ⟨0⟩
    obtain ⟨g, hg⟩ := TopologicalSpace.exists_dense_seq B
    refine ⟨g, ?_⟩
    intro b
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x0 : StdHilbert B := StdHilbert.stdSingle B 0 (MulOpposite.op b)
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (tendsto_rsmul_self_approx (B := B) x0)
      (ε / 2) (by linarith)
    let u : B := cfcₙ (fun t : ℝ => t / (t + ((k + 1 : ℕ) : ℝ)⁻¹)) (innerR B x0 x0)
    have h1 : ‖b - b * u‖ < ε / 2 := by
      have hdist : ‖rsmul x0 u - x0‖ < ε / 2 := by
        simpa [dist_eq_norm, u] using hk k (le_refl k)
      have hcoord : ‖(rsmul x0 u - x0).seq 0‖ ≤ ‖rsmul x0 u - x0‖ :=
        StdHilbert.norm_seq_le_norm (rsmul x0 u - x0) 0
      have hval : (rsmul x0 u - x0).seq 0 = b * u - b := by
        change (StdHilbert.stdSingle B 0 (MulOpposite.op b)).seq 0 * u -
          (StdHilbert.stdSingle B 0 (MulOpposite.op b)).seq 0 = b * u - b
        simp [StdHilbert.stdSingle_apply_seq]
      rw [norm_sub_rev, ← hval]
      exact hcoord.trans_lt hdist
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
      Metric.mem_closure_iff.mp (hg b) (ε / (2 * (‖u‖ + 1))) (by positivity)
    refine ⟨g n * u, Submodule.subset_span ⟨n, u, rfl⟩, ?_⟩
    rw [dist_eq_norm] at hn ⊢
    calc ‖b - g n * u‖
        ≤ ‖b - b * u‖ + ‖(b - g n) * u‖ := by
          have : b - g n * u = (b - b * u) + (b - g n) * u := by
            rw [sub_mul]; abel
          rw [this]; exact norm_add_le _ _
      _ < ε / 2 + ‖b - g n‖ * ‖u‖ := by
          have h2 : ‖(b - g n) * u‖ ≤ ‖b - g n‖ * ‖u‖ := norm_mul_le _ _
          linarith
      _ ≤ ε / 2 + (ε / (2 * (‖u‖ + 1))) * (‖u‖ + 1) := by
          gcongr; linarith
      _ = ε := by field_simp; ring

lemma isSigmaUnital_of_equiv {B B' : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
    (e : B ≃⋆ₐ[ℂ] B') [IsSigmaUnital B] : IsSigmaUnital B' where
  out := by
    obtain ⟨g, hg⟩ := IsSigmaUnital.out (B := B)
    refine ⟨fun n => e (g n), ?_⟩
    let SB := Submodule.span ℂ { y : B | ∃ (n : ℕ) (b : B), y = g n * b }
    let SB' := Submodule.span ℂ { y : B' | ∃ (n : ℕ) (b : B'), y = e (g n) * b }
    have hmap : ∀ x ∈ SB, e x ∈ SB' := fun x hx =>
      Submodule.span_induction
        (by rintro _ ⟨n, b, rfl⟩; rw [map_mul]; exact Submodule.subset_span ⟨n, e b, rfl⟩)
        (by simp)
        (fun a b _ _ ha hb => by rw [map_add]; exact SB'.add_mem ha hb)
        (fun c a _ ha => by rw [map_smul]; exact SB'.smul_mem c ha) hx
    have hnorm : ∀ x : B, ‖e x‖ = ‖x‖ := fun x => StarAlgEquiv.norm_map e x
    intro y
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp (hg (e.symm y)) ε hε
    refine ⟨e x, hmap x hx, ?_⟩
    rw [dist_eq_norm, show y - e x = e (e.symm y - x) by rw [map_sub, e.apply_symm_apply], hnorm]
    simpa [dist_eq_norm] using hdist

end SigmaUnital

/-! ### Helper: Gram matrix positivity and operator bounds -/

section MatrixSqrt

private lemma nonneg_entrywise_of_nonneg_gram {B E : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E] {B' : Type*} [NonUnitalCStarAlgebra B'] [PartialOrder B']
    [StarOrderedRing B'] (ψ : B →⋆ₙₐ[ℂ] B') {n : ℕ} (x : Fin n → E) (b : Fin n → B') :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (b i) * ψ (innerR B (x i) (x j)) * b j := by
  let G : CStarMatrix (Fin n) (Fin n) B := CStarMatrix.ofMatrix fun i j => innerR B (x i) (x j)
  have hG_nn : 0 ≤ G := gram_cstarMatrix_nonneg x
  let inrB : B →⋆ₙₐ[ℂ] Unitization ℂ B := Unitization.inrNonUnitalStarAlgHom ℂ B
  let inrB' : B' →⋆ₙₐ[ℂ] Unitization ℂ B' := Unitization.inrNonUnitalStarAlgHom ℂ B'
  let φ : CStarMatrix (Fin n) (Fin n) B →⋆ₙₐ[ℂ]
      Adjointable (Unitization ℂ B) (StdFinite n (Unitization ℂ B))
        (StdFinite n (Unitization ℂ B)) :=
    (cstarMatrixToAdjointable (Unitization ℂ B) n).comp (CStarMatrix.mapₙₐ inrB)
  have hφG_nn : 0 ≤ φ G := by
    have hinj_inr : Function.Injective inrB := Unitization.inr_injective (R := ℂ)
    have hinj_φ : Function.Injective φ :=
      (cstarMatrixToAdjointable_injective n).comp fun M N h => by
        ext i j; exact hinj_inr (congrFun (congrFun h i) j)
    rw [← map_zero φ]
    exact (NonUnitalStarAlgHom.map_le_map_iff φ hinj_φ).mpr hG_nn
  obtain ⟨S, hS_eq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hφG_nn
  let e : Fin n → StdFinite n (Unitization ℂ B) := fun i =>
    (WithCStarModule.equiv (Unitization ℂ B)ᵐᵒᵖ _).symm (Pi.single i (MulOpposite.op 1))
  let R : Fin n → Fin n → Unitization ℂ B := fun k i => ((S (e i)) k).unop
  have hentry : ∀ i j : Fin n,
      (Unitization.inr (innerR B (x i) (x j)) : Unitization ℂ B) =
        ∑ k : Fin n, star (R k i) * R k j := fun i j => by
    have hlhs : innerR (Unitization ℂ B) (e i) ((φ G) (e j)) =
        Unitization.inr (innerR B (x i) (x j)) := by
      simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def,
        WithCStarModule.equiv_symm_pi_apply, Finset.unop_sum, MulOpposite.unop_mul,
        MulOpposite.unop_star, e, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp [φ, cstarMatrixToAdjointable, G, inrB, Pi.single_apply]; rfl
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hrhs : innerR (Unitization ℂ B) (e i) ((φ G) (e j)) =
        ∑ k : Fin n, star (R k i) * R k j := by
      rw [hS_eq]
      change innerR (Unitization ℂ B) (e i) (S.adjointFun (S (e j))) = _
      rw [← S.inner_map_left]
      simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def,
        Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_star, R]
    exact hlhs.symm.trans hrhs
  let ψU : Unitization ℂ B →⋆ₐ[ℂ] Unitization ℂ B' := Unitization.starMap ψ
  have hsum_nn : (0 : Unitization ℂ B') ≤
      inrB' (∑ i : Fin n, ∑ j : Fin n, star (b i) * ψ (innerR B (x i) (x j)) * b j) := by
    have hsum_eq :
        inrB' (∑ i : Fin n, ∑ j : Fin n, star (b i) * ψ (innerR B (x i) (x j)) * b j) =
        ∑ k : Fin n,
          star (∑ j : Fin n, ψU (R k j) * inrB' (b j)) *
            (∑ j : Fin n, ψU (R k j) * inrB' (b j)) := by
      rw [map_sum]
      calc ∑ i : Fin n, inrB' (∑ j : Fin n, star (b i) * ψ (innerR B (x i) (x j)) * b j)
          = ∑ i : Fin n, ∑ j : Fin n,
              star (inrB' (b i)) * ψU (Unitization.inr (innerR B (x i) (x j))) * inrB' (b j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [inrB', ψU, map_mul, map_star]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              star (inrB' (b i)) * (star (ψU (R k i)) * ψU (R k j)) * inrB' (b j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hentry i j, map_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by rw [map_mul, map_star]
        _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
              star (inrB' (b i)) * (star (ψU (R k i)) * ψU (R k j)) * inrB' (b j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              star (inrB' (b i)) * (star (ψU (R k i)) * ψU (R k j)) * inrB' (b j) :=
            Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              star (ψU (R k i) * inrB' (b i)) * (ψU (R k j) * inrB' (b j)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by simp [star_mul, mul_assoc]
        _ = ∑ k : Fin n,
              star (∑ i : Fin n, ψU (R k i) * inrB' (b i)) *
                (∑ j : Fin n, ψU (R k j) * inrB' (b j)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [hsum_eq]
    exact Finset.sum_nonneg fun k _ => star_mul_self_nonneg _
  have hinj_inr' : Function.Injective inrB' := Unitization.inr_injective (R := ℂ)
  rw [← map_zero inrB'] at hsum_nn
  exact (NonUnitalStarAlgHom.map_le_map_iff inrB' hinj_inr').mp hsum_nn

private lemma gram_op_le_norm_sq {B E F : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
    [CompleteSpace F]
    {B' : Type*} [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
    (ψ : B →⋆ₙₐ[ℂ] B') (T : Adjointable B E F) {n : ℕ} (x : Fin n → E) (b : Fin n → B') :
    ∑ i : Fin n, ∑ j : Fin n, star (b i) * ψ (innerR B (T (x i)) (T (x j))) * b j ≤
      (‖T‖ ^ 2) • ∑ i : Fin n, ∑ j : Fin n, star (b i) * ψ (innerR B (x i) (x j)) * b j := by
  have hnn : 0 ≤ (‖T‖ ^ 2 : ℝ) • Adjointable.id B E - T.adj.comp T := by
    have hnorm : ‖T.adj.comp T‖ ≤ ‖T‖ ^ 2 := by
      rw [Adjointable.norm_adj_comp_self, sq]
    have hsa : IsSelfAdjoint (T.adj.comp T) := Adjointable.ext fun _ => rfl
    refine sub_nonneg.mpr ?_
    have halg_eq : ∀ r : ℝ,
        algebraMap ℝ (Adjointable B E E) r = r • Adjointable.id B E := fun r =>
      Adjointable.ext fun x => by
        rw [IsScalarTower.algebraMap_apply ℝ ℂ (Adjointable B E E) r,
          Algebra.algebraMap_eq_smul_one]
        change (r : ℂ) • x = r • x
        exact Complex.coe_smul r x
    have h1 : T.adj.comp T ≤ algebraMap ℝ (Adjointable B E E) ‖T.adj.comp T‖ :=
      IsSelfAdjoint.le_algebraMap_norm_self (T.adj.comp T) hsa
    have h2 : algebraMap ℝ (Adjointable B E E) ‖T.adj.comp T‖ ≤
        algebraMap ℝ (Adjointable B E E) (‖T‖ ^ 2) := by
      refine sub_nonneg.mp ?_
      rw [← map_sub]
      rw [show (algebraMap ℝ (Adjointable B E E)) (‖T‖ ^ 2 - ‖T.adj.comp T‖) =
          (√(‖T‖ ^ 2 - ‖T.adj.comp T‖) • Adjointable.id B E).adj.comp
            (√(‖T‖ ^ 2 - ‖T.adj.comp T‖) • Adjointable.id B E) from
        Adjointable.ext fun x => by
          rw [halg_eq]
          change (‖T‖ ^ 2 - ‖T.adj.comp T‖) • x =
            √(‖T‖ ^ 2 - ‖T.adj.comp T‖) • (√(‖T‖ ^ 2 - ‖T.adj.comp T‖) • x)
          rw [smul_smul, Real.mul_self_sqrt (sub_nonneg.mpr hnorm)]]
      exact star_mul_self_nonneg _
    exact (halg_eq (‖T‖ ^ 2)) ▸ h1.trans h2
  obtain ⟨S, hS_sq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hnn
  have hdiff : (‖T‖ ^ 2) •
      ∑ i : Fin n, ∑ j : Fin n, star (b i) * ψ (innerR B (x i) (x j)) * b j -
      ∑ i : Fin n, ∑ j : Fin n, star (b i) * ψ (innerR B (T (x i)) (T (x j))) * b j =
      ∑ i : Fin n, ∑ j : Fin n, star (b i) * ψ (innerR B (S (x i)) (S (x j))) * b j := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : innerR B (S (x i)) (S (x j)) =
        (‖T‖ ^ 2) • innerR B (x i) (x j) - innerR B (T (x i)) (T (x j)) := by
      have hS' : (S.adj.comp S) (x j) = ((‖T‖ ^ 2 : ℝ) • Adjointable.id B E - T.adj.comp T) (x j) :=
        congrArg (fun R : Adjointable B E E => R (x j)) hS_sq.symm
      rw [S.inner_map_left, show S.adjointFun (S.toFun (x j)) = (S.adj.comp S) (x j) from rfl, hS']
      change innerR B (x i) ((‖T‖ ^ 2 : ℝ) • x j - T.adj (T (x j))) = _
      rw [innerR_sub_right, ← Complex.coe_smul (‖T‖ ^ 2) (x j), innerR_smul_right,
        Complex.coe_smul (‖T‖ ^ 2) (innerR B (x i) (x j)),
        show innerR B (x i) (T.adj.toFun (T.toFun (x j))) =
          innerR B (x i) (T.adjointFun (T.toFun (x j))) from rfl, ← T.inner_map_left]
    have hψ : ψ (innerR B (S (x i)) (S (x j))) =
        (‖T‖ ^ 2) • ψ (innerR B (x i) (x j)) - ψ (innerR B (T (x i)) (T (x j))) := by
      rw [hinner, map_sub, ← Complex.coe_smul (‖T‖ ^ 2) (innerR B (x i) (x j)), map_smul,
        Complex.coe_smul (‖T‖ ^ 2) (ψ (innerR B (x i) (x j)))]
    rw [hψ, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  exact sub_nonneg.mp (hdiff ▸ nonneg_entrywise_of_nonneg_gram ψ (fun i => S (x i)) b)

private lemma exists_fin_rep_tensor {E B' : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup B'] [Module ℂ B']
    (z : E ⊗[ℂ] B') :
    ∃ (n : ℕ) (x : Fin n → E) (b : Fin n → B'), z = ∑ i : Fin n, x i ⊗ₜ[ℂ] b i := by
  induction z using TensorProduct.inductionOn with
  | tmul x b => exact ⟨1, fun _ => x, fun _ => b, by simp⟩
  | add z₁ z₂ ih₁ ih₂ =>
    obtain ⟨n₁, x₁, b₁, rfl⟩ := ih₁
    obtain ⟨n₂, x₂, b₂, rfl⟩ := ih₂
    refine ⟨n₁ + n₂,
      fun i => match finSumFinEquiv.symm i with | .inl j => x₁ j | .inr j => x₂ j,
      fun i => match finSumFinEquiv.symm i with | .inl j => b₁ j | .inr j => b₂ j, ?_⟩
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp

end MatrixSqrt

/-! ### Pushforward Hilbert C*-module `E ⊗_ψ B'` -/

section Pushforward

variable {B B' E F : Type*}
variable [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]

/-- Algebraic tensor product `E ⊗_ℂ B'` before separating and completing in the pushforward
`B'`-valued inner product. -/
abbrev PrePushforward (B B' E : Type*)
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B']
    [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  E ⊗[ℂ] B'

section PrePushforwardInner

variable (ψ : B →⋆ₙₐ[ℂ] B')

def preInnerRight (x₁ : E) (b₁ : B') : E ⊗[ℂ] B' →ₗ[ℂ] B' :=
  TensorProduct.lift
    { toFun := fun x₂ =>
        { toFun := fun b₂ => star b₁ * ψ (innerR B x₁ x₂) * b₂
          map_add' := fun _ _ => mul_add _ _ _
          map_smul' := fun c b₂ => by simp [mul_smul_comm] }
      map_add' := fun x₂ y₂ => LinearMap.ext fun b₂ => by
        simp [innerR_add_right, map_add, mul_add, add_mul]
      map_smul' := fun c x₂ => LinearMap.ext fun b₂ => by
        simp [innerR_smul_right, map_smul, mul_smul_comm, smul_mul_assoc] }

/-- `B'`-valued sesquilinear form on `E ⊗_ℂ B'`:
`⟨x₁ ⊗ b₁, x₂ ⊗ b₂⟩ = b₁* ψ(⟨x₁, x₂⟩_B) b₂`. -/
def preInner (z w : E ⊗[ℂ] B') : B' :=
  let F : E →ₗ[ℂ] B' →ₗ[ℂ] B' :=
    { toFun := fun x₁ =>
        { toFun := fun b₁ => star (preInnerRight ψ x₁ b₁ w)
          map_add' := fun b₁ c₁ => by
            rw [← star_add]
            congr 1
            have : preInnerRight ψ x₁ (b₁ + c₁) = preInnerRight ψ x₁ b₁ + preInnerRight ψ x₁ c₁ :=
              TensorProduct.ext' fun x₂ b₂ => by simp [preInnerRight, star_add, add_mul]
            exact congrArg (fun f : E ⊗[ℂ] B' →ₗ[ℂ] B' => f w) this
          map_smul' := fun c b₁ => by
            change star (preInnerRight ψ x₁ (c • b₁) w) = c • star (preInnerRight ψ x₁ b₁ w)
            rw [show c • star (preInnerRight ψ x₁ b₁ w) = star (star c • preInnerRight ψ x₁ b₁ w) by
              rw [star_smul, star_star]]
            congr 1
            have : preInnerRight ψ x₁ (c • b₁) = star c • preInnerRight ψ x₁ b₁ :=
              TensorProduct.ext' fun x₂ b₂ => by
                simp [preInnerRight, star_smul, smul_mul_assoc]
            simpa using congrArg (fun f : E ⊗[ℂ] B' →ₗ[ℂ] B' => f w) this }
      map_add' := fun x₁ y₁ => LinearMap.ext fun b₁ => by
        change star (preInnerRight ψ (x₁ + y₁) b₁ w) =
          star (preInnerRight ψ x₁ b₁ w) + star (preInnerRight ψ y₁ b₁ w)
        rw [← star_add]; congr 1
        have : preInnerRight ψ (x₁ + y₁) b₁ = preInnerRight ψ x₁ b₁ + preInnerRight ψ y₁ b₁ :=
          TensorProduct.ext' fun x₂ b₂ => by
            simp [preInnerRight, innerR_add_left, map_add, mul_add, add_mul]
        exact congrArg (fun f : E ⊗[ℂ] B' →ₗ[ℂ] B' => f w) this
      map_smul' := fun c x₁ => LinearMap.ext fun b₁ => by
        change star (preInnerRight ψ (c • x₁) b₁ w) = c • star (preInnerRight ψ x₁ b₁ w)
        rw [show c • star (preInnerRight ψ x₁ b₁ w) = star (star c • preInnerRight ψ x₁ b₁ w) by
          rw [star_smul, star_star]]
        congr 1
        have : preInnerRight ψ (c • x₁) b₁ = star c • preInnerRight ψ x₁ b₁ :=
          TensorProduct.ext' fun x₂ b₂ => by
            simp [preInnerRight, innerR_smul_left, map_smul, mul_smul_comm, smul_mul_assoc]
        simpa using congrArg (fun f : E ⊗[ℂ] B' →ₗ[ℂ] B' => f w) this }
  star (TensorProduct.lift F z)

omit [PartialOrder B'] [StarOrderedRing B'] in
@[simp]
lemma preInner_tmul (x₁ x₂ : E) (b₁ b₂ : B') :
    preInner ψ (x₁ ⊗ₜ[ℂ] b₁) (x₂ ⊗ₜ[ℂ] b₂) = star b₁ * ψ (innerR B x₁ x₂) * b₂ := by
  simp [preInner, preInnerRight]

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preInner_add_left (z₁ z₂ w : E ⊗[ℂ] B') :
    preInner ψ (z₁ + z₂) w = preInner ψ z₁ w + preInner ψ z₂ w := by
  simp [preInner, map_add, star_add]

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preInner_zero_left (w : E ⊗[ℂ] B') : preInner ψ 0 w = 0 := by
  simp [preInner]

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preInner_neg_left (z w : E ⊗[ℂ] B') : preInner ψ (-z) w = -preInner ψ z w := by
  simp [preInner, map_neg, star_neg]

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preInner_smul_left (c : ℂ) (z w : E ⊗[ℂ] B') :
    preInner ψ (c • z) w = star c • preInner ψ z w := by
  simp [preInner, map_smul, star_smul]

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preInner_sum_left {ι : Type*} (s : Finset ι) (z : ι → E ⊗[ℂ] B') (w : E ⊗[ℂ] B') :
    preInner ψ (∑ i ∈ s, z i) w = ∑ i ∈ s, preInner ψ (z i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [preInner_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, preInner_add_left, ih, Finset.sum_insert ha]

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preInner_add_right (z w₁ w₂ : E ⊗[ℂ] B') :
    preInner ψ z (w₁ + w₂) = preInner ψ z w₁ + preInner ψ z w₂ := by
  induction z using TensorProduct.inductionOn with
  | tmul x b => simp [preInner, preInnerRight, map_add, star_add]
  | add z₁ z₂ ih₁ ih₂ => rw [preInner_add_left, ih₁, ih₂, preInner_add_left, preInner_add_left]; abel

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preInner_zero_right (z : E ⊗[ℂ] B') : preInner ψ z 0 = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x b => simp [preInner, preInnerRight]
  | add z₁ z₂ ih₁ ih₂ => rw [preInner_add_left, ih₁, ih₂, add_zero]

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preInner_neg_right (z w : E ⊗[ℂ] B') : preInner ψ z (-w) = -preInner ψ z w := by
  induction z using TensorProduct.inductionOn with
  | tmul x b => simp [preInner, preInnerRight, map_neg, star_neg]
  | add z₁ z₂ ih₁ ih₂ => rw [preInner_add_left, ih₁, ih₂, preInner_add_left]; abel

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preInner_smul_right (c : ℂ) (z w : E ⊗[ℂ] B') :
    preInner ψ z (c • w) = c • preInner ψ z w := by
  induction z using TensorProduct.inductionOn with
  | tmul x b => simp [preInner, preInnerRight, map_smul, star_smul]
  | add z₁ z₂ ih₁ ih₂ => rw [preInner_add_left, ih₁, ih₂, preInner_add_left, smul_add]

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preInner_sum_right {ι : Type*} (s : Finset ι) (z : E ⊗[ℂ] B') (w : ι → E ⊗[ℂ] B') :
    preInner ψ z (∑ i ∈ s, w i) = ∑ i ∈ s, preInner ψ z (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [preInner_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, preInner_add_right, ih, Finset.sum_insert ha]

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preInner_star (z w : E ⊗[ℂ] B') :
    star (preInner ψ z w) = preInner ψ w z := by
  induction z using TensorProduct.inductionOn with
  | tmul x₁ b₁ =>
    induction w using TensorProduct.inductionOn with
    | tmul x₂ b₂ => simp [preInner_tmul, star_mul, mul_assoc, ← map_star, star_innerR]
    | add w₁ w₂ ih₁ ih₂ => rw [preInner_add_right, star_add, ih₁, ih₂, preInner_add_left]
  | add z₁ z₂ ih₁ ih₂ => rw [preInner_add_left, star_add, ih₁, ih₂, preInner_add_right]

/-- Right `B'`-module action on `E ⊗_ℂ B'`: `(x ⊗ b₁) ⬝ b₂ = x ⊗ (b₁ * b₂)`. -/
def preRsmul (b : B') : E ⊗[ℂ] B' →ₗ[ℂ] E ⊗[ℂ] B' :=
  TensorProduct.map LinearMap.id
    { toFun := fun c => c * b
      map_add' := fun _ _ => add_mul _ _ _
      map_smul' := fun r c => smul_mul_assoc r c b }

omit [PartialOrder B'] [StarOrderedRing B'] in
@[simp]
lemma preRsmul_tmul (x : E) (c b : B') :
    preRsmul b (x ⊗ₜ[ℂ] c) = x ⊗ₜ[ℂ] (c * b) := rfl

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preInner_rsmul_right (z w : E ⊗[ℂ] B') (b : B') :
    preInner ψ z (preRsmul b w) = preInner ψ z w * b := by
  induction z using TensorProduct.inductionOn with
  | tmul x₁ b₁ =>
    induction w using TensorProduct.inductionOn with
    | tmul x₂ b₂ => simp [preRsmul_tmul, preInner_tmul, mul_assoc]
    | add w₁ w₂ ih₁ ih₂ => rw [map_add, preInner_add_right, ih₁, ih₂, preInner_add_right, add_mul]
  | add z₁ z₂ ih₁ ih₂ => rw [preInner_add_left, ih₁, ih₂, preInner_add_left, add_mul]

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preInner_rsmul_left (z w : E ⊗[ℂ] B') (b : B') :
    preInner ψ (preRsmul b z) w = star b * preInner ψ z w := by
  rw [← preInner_star, preInner_rsmul_right, star_mul, preInner_star]

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preRsmul_mul (z : E ⊗[ℂ] B') (b c : B') :
    preRsmul c (preRsmul b z) = preRsmul (b * c) z := by
  induction z using TensorProduct.inductionOn with
  | tmul x a => simp [preRsmul_tmul, mul_assoc]
  | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preRsmul_add_right (z : E ⊗[ℂ] B') (b c : B') :
    preRsmul (b + c) z = preRsmul b z + preRsmul c z := by
  induction z using TensorProduct.inductionOn with
  | tmul x a => simp [preRsmul_tmul, mul_add, TensorProduct.tmul_add]
  | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]; abel

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preRsmul_zero_right (z : E ⊗[ℂ] B') : preRsmul (0 : B') z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x a => simp [preRsmul_tmul]
  | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preRsmul_smul_right (r : ℂ) (z : E ⊗[ℂ] B') (b : B') :
    preRsmul (r • b) z = r • preRsmul b z := by
  induction z using TensorProduct.inductionOn with
  | tmul x a => simp [preRsmul_tmul, mul_smul_comm, TensorProduct.tmul_smul]
  | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂, smul_add]

lemma preInner_self_nonneg [CompleteSpace E] (z : E ⊗[ℂ] B') :
    0 ≤ preInner ψ z z := by
  obtain ⟨n, x, b, rfl⟩ := exists_fin_rep_tensor z
  rw [preInner_sum_left]
  have heq : ∑ i : Fin n, preInner ψ (x i ⊗ₜ[ℂ] b i) (∑ j : Fin n, x j ⊗ₜ[ℂ] b j) =
      ∑ i : Fin n, ∑ j : Fin n, star (b i) * ψ (innerR B (x i) (x j)) * b j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [preInner_sum_right]
    refine Finset.sum_congr rfl fun j _ => preInner_tmul ψ _ _ _ _
  rw [heq]
  exact nonneg_entrywise_of_nonneg_gram ψ x b

/-- Cauchy–Schwarz inequality for `preInner` (Lance Prop. 1.1). -/
lemma preInner_self_mul_self_le [CompleteSpace E] (z w : E ⊗[ℂ] B') :
    star (preInner ψ z w) * preInner ψ z w ≤
      ‖preInner ψ z z‖ • preInner ψ w w := by
  let t : B' := preInner ψ z w
  have hexpand : ∀ r : ℝ,
      preInner ψ (preRsmul t z - r • w) (preRsmul t z - r • w) =
        star t * preInner ψ z z * t - (2 * r) • (star t * t) + r ^ 2 • preInner ψ w w := fun r => by
    have hsm : r • w = (r : ℂ) • w := (Complex.coe_smul r w).symm
    rw [hsm]
    simp only [sub_eq_add_neg, preInner_add_left, preInner_add_right,
      preInner_neg_left, preInner_neg_right, preInner_rsmul_left, preInner_rsmul_right,
      preInner_smul_left, preInner_smul_right, Complex.star_def, Complex.conj_ofReal]
    have htw : preInner ψ w z = star t := (preInner_star ψ z w).symm
    rw [htw, add_mul]
    simp only [smul_add, smul_neg, neg_mul, smul_mul_assoc]
    rw [show (r : ℂ) • ((r : ℂ) • preInner ψ w w) = r ^ 2 • preInner ψ w w by
      rw [smul_smul, ← Complex.coe_smul]; congr 1; push_cast; ring,
      show (2 * r) • (star t * t) = (r : ℂ) • (star t * t) + (r : ℂ) • (star t * t) by
        rw [← add_smul, ← Complex.coe_smul]; congr 1; push_cast; ring]
    simp only [mul_assoc, t]
    abel
  by_cases hz : ‖preInner ψ z z‖ = 0
  · have hzz : preInner ψ z z = 0 := norm_eq_zero.mp hz
    have hsq_le : ∀ r : ℝ, 0 < r → ‖t‖ ^ 2 ≤ (r / 2) * ‖preInner ψ w w‖ := fun r hr => by
      have hnn := preInner_self_nonneg ψ (preRsmul t z - r • w)
      rw [hexpand r, hzz, mul_zero, zero_mul, zero_sub] at hnn
      have hsc : 0 ≤ (2 * r)⁻¹ • (-((2 * r) • (star t * t)) + r ^ 2 • preInner ψ w w) :=
        smul_nonneg (by positivity) hnn
      rw [smul_add, smul_neg, smul_smul, smul_smul,
        inv_mul_cancel₀ (by positivity : (2 * r : ℝ) ≠ 0), one_smul,
        show (2 * r)⁻¹ * r ^ 2 = r / 2 by field_simp [hr.ne']] at hsc
      have hle : star t * t ≤ (r / 2) • preInner ψ w w := by
        simpa [sub_eq_add_neg, add_comm] using hsc
      calc ‖t‖ ^ 2 = ‖star t * t‖ := by rw [CStarRing.norm_star_mul_self, sq]
        _ ≤ ‖(r / 2) • preInner ψ w w‖ :=
            CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (star_mul_self_nonneg t)
        _ = (r / 2) * ‖preInner ψ w w‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have ht0 : ‖t‖ ^ 2 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hw : 0 < ‖preInner ψ w w‖ + 1 := by positivity
      have := hsq_le (‖t‖ ^ 2 / (‖preInner ψ w w‖ + 1)) (by positivity)
      have hlt : (‖t‖ ^ 2 / (‖preInner ψ w w‖ + 1) / 2) * ‖preInner ψ w w‖ < ‖t‖ ^ 2 := by
        have h1 : ‖preInner ψ w w‖ < 2 * (‖preInner ψ w w‖ + 1) := by linarith [norm_nonneg (preInner ψ w w)]
        rw [show (‖t‖ ^ 2 / (‖preInner ψ w w‖ + 1) / 2) * ‖preInner ψ w w‖ =
            ‖t‖ ^ 2 * (‖preInner ψ w w‖ / (2 * (‖preInner ψ w w‖ + 1))) by field_simp]
        exact mul_lt_of_lt_one_right hpos (by rwa [div_lt_one (by positivity)])
      linarith
    have hteq : preInner ψ z w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg t])
    simp [hteq, hz]
  · have hzpos : 0 < ‖preInner ψ z z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    let c : ℝ := ‖preInner ψ z z‖
    have hnn := preInner_self_nonneg ψ (preRsmul t z - c • w)
    rw [hexpand c] at hnn
    have hstz : star t * preInner ψ z z * t ≤ c • (star t * t) := by
      simpa only [mul_assoc, c] using
        CStarAlgebra.star_left_conjugate_le_norm_smul t (preInner ψ z z)
          (preInner_self_nonneg ψ z).isSelfAdjoint
    have hstep : 0 ≤ c ^ 2 • preInner ψ w w - c • (star t * t) := by
      have hdiff : c ^ 2 • preInner ψ w w - c • (star t * t) =
          (star t * preInner ψ z z * t - (2 * c) • (star t * t) + c ^ 2 • preInner ψ w w) +
          (c • (star t * t) - star t * preInner ψ z z * t) := by
        rw [show (2 * c) • (star t * t) = c • (star t * t) + c • (star t * t) by
          rw [← add_smul]; congr 1; ring]
        abel
      rw [hdiff]
      exact add_nonneg hnn (sub_nonneg.mpr hstz)
    have hsc : 0 ≤ c⁻¹ • (c ^ 2 • preInner ψ w w - c • (star t * t)) :=
      smul_nonneg (by positivity) hstep
    rw [smul_sub, smul_smul, smul_smul,
      show c⁻¹ * c ^ 2 = c by field_simp [hzpos.ne'],
      inv_mul_cancel₀ hzpos.ne', one_smul] at hsc
    exact sub_nonneg.mp hsc

lemma norm_preInner_le [CompleteSpace E] (z w : E ⊗[ℂ] B') :
    ‖preInner ψ z w‖ ≤ √‖preInner ψ z z‖ * √‖preInner ψ w w‖ := by
  have hsq : ‖preInner ψ z w‖ ^ 2 ≤ (√‖preInner ψ z z‖ * √‖preInner ψ w w‖) ^ 2 := by
    calc ‖preInner ψ z w‖ ^ 2
        = ‖star (preInner ψ z w) * preInner ψ z w‖ := by rw [CStarRing.norm_star_mul_self, sq]
      _ ≤ ‖‖preInner ψ z z‖ • preInner ψ w w‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg
            (preInner_self_mul_self_le ψ z w) (star_mul_self_nonneg _)
      _ = ‖preInner ψ z z‖ * ‖preInner ψ w w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      _ = (√‖preInner ψ z z‖ * √‖preInner ψ w w‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  nlinarith [norm_nonneg (preInner ψ z w),
    mul_nonneg (Real.sqrt_nonneg ‖preInner ψ z z‖) (Real.sqrt_nonneg ‖preInner ψ w w‖)]

/-- Seminorm on `E ⊗_ℂ B'` induced by `preInner`. -/
noncomputable def preNorm (z : E ⊗[ℂ] B') : ℝ := √‖preInner ψ z z‖

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preNorm_nonneg (z : E ⊗[ℂ] B') : 0 ≤ preNorm ψ z := Real.sqrt_nonneg _

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preNorm_zero : preNorm ψ (0 : E ⊗[ℂ] B') = 0 := by
  simp [preNorm, preInner_zero_left]

lemma preNorm_add_le [CompleteSpace E] (z w : E ⊗[ℂ] B') :
    preNorm ψ (z + w) ≤ preNorm ψ z + preNorm ψ w := by
  have hsq : ‖preInner ψ (z + w) (z + w)‖ ≤ (preNorm ψ z + preNorm ψ w) ^ 2 := by
    rw [preInner_add_left, preInner_add_right, preInner_add_right]
    calc ‖preInner ψ z z + preInner ψ z w + (preInner ψ w z + preInner ψ w w)‖
        ≤ ‖preInner ψ z z‖ + ‖preInner ψ z w‖ + (‖preInner ψ w z‖ + ‖preInner ψ w w‖) :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ ‖preInner ψ z z‖ + preNorm ψ z * preNorm ψ w +
          (preNorm ψ w * preNorm ψ z + ‖preInner ψ w w‖) := by
          have h1 : ‖preInner ψ z w‖ ≤ preNorm ψ z * preNorm ψ w := norm_preInner_le ψ z w
          have h2 : ‖preInner ψ w z‖ ≤ preNorm ψ w * preNorm ψ z := norm_preInner_le ψ w z
          linarith
      _ = (preNorm ψ z + preNorm ψ w) ^ 2 := by
          simp only [preNorm]; ring_nf
          rw [Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]; ring
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (preNorm_nonneg ψ z) (preNorm_nonneg ψ w), hsq⟩

omit [PartialOrder B'] [StarOrderedRing B'] in
lemma preNorm_smul (c : ℂ) (z : E ⊗[ℂ] B') :
    preNorm ψ (c • z) = ‖c‖ * preNorm ψ z := by
  simp only [preNorm, preInner_smul_left, preInner_smul_right, smul_smul, norm_smul,
    norm_mul, Complex.star_def, Complex.norm_conj]
  rw [← sq, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

lemma preNorm_rsmul_le [CompleteSpace E] (z : E ⊗[ℂ] B') (b : B') :
    preNorm ψ (preRsmul b z) ≤ preNorm ψ z * ‖b‖ := by
  have hsq : ‖preInner ψ (preRsmul b z) (preRsmul b z)‖ ≤ (preNorm ψ z * ‖b‖) ^ 2 := by
    rw [preInner_rsmul_left, preInner_rsmul_right, ← mul_assoc]
    have hle : star b * preInner ψ z z * b ≤ ‖preInner ψ z z‖ • (star b * b) := by
      simpa only [mul_assoc] using
        CStarAlgebra.star_left_conjugate_le_norm_smul b (preInner ψ z z)
          (preInner_self_nonneg ψ z).isSelfAdjoint
    have hnn : 0 ≤ star b * preInner ψ z z * b := by
      simpa only [mul_assoc] using
        star_left_conjugate_nonneg (preInner_self_nonneg ψ z) b
    calc ‖star b * preInner ψ z z * b‖
        ≤ ‖‖preInner ψ z z‖ • (star b * b)‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hnn
      _ = ‖preInner ψ z z‖ * ‖b‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), CStarRing.norm_star_mul_self, sq]
      _ = (preNorm ψ z * ‖b‖) ^ 2 := by
          simp only [preNorm, mul_pow, Real.sq_sqrt (norm_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (preNorm_nonneg ψ z) (norm_nonneg b), hsq⟩

/-- Null submodule `{ z ∈ E ⊗_ℂ B' | ⟨z, z⟩ = 0 }`. -/
def preNullSubmodule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E] : Submodule ℂ (E ⊗[ℂ] B') where
  carrier := { z | preInner ψ z z = 0 }
  zero_mem' := preInner_zero_left ψ 0
  add_mem' {z w} hz hw := by
    have h0 : preNorm ψ (z + w) ≤ 0 := by
      have := preNorm_add_le ψ z w
      have hz' : preInner ψ z z = 0 := hz
      have hw' : preInner ψ w w = 0 := hw
      simpa only [preNorm, hz', hw', norm_zero, Real.sqrt_zero, add_zero] using this
    have hsqrt : √‖preInner ψ (z + w) (z + w)‖ = 0 :=
      le_antisymm h0 (preNorm_nonneg ψ _)
    exact norm_eq_zero.mp ((Real.sqrt_eq_zero (norm_nonneg _)).mp hsqrt)
  smul_mem' c z hz := by
    have hz' : preInner ψ z z = 0 := hz
    change preInner ψ (c • z) (c • z) = 0
    rw [preInner_smul_left, preInner_smul_right, hz', smul_zero, smul_zero]

lemma mem_preNullSubmodule_iff [CompleteSpace E] {z : E ⊗[ℂ] B'} :
    z ∈ preNullSubmodule ψ E ↔ preInner ψ z z = 0 := Iff.rfl

lemma preInner_eq_zero_of_mem_left [CompleteSpace E] {z : E ⊗[ℂ] B'}
    (hz : z ∈ preNullSubmodule ψ E) (w : E ⊗[ℂ] B') : preInner ψ z w = 0 := by
  have hle := norm_preInner_le ψ z w
  rw [show preInner ψ z z = 0 from hz, norm_zero, Real.sqrt_zero, zero_mul] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

lemma preInner_eq_zero_of_mem_right [CompleteSpace E] (z : E ⊗[ℂ] B') {w : E ⊗[ℂ] B'}
    (hw : w ∈ preNullSubmodule ψ E) : preInner ψ z w = 0 := by
  rw [← preInner_star, preInner_eq_zero_of_mem_left ψ hw z, star_zero]

/-- Separated pre-Hilbert `B'`-module `(E ⊗_ℂ B') / N`. -/
abbrev PrePushforwardQuot (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E] := (E ⊗[ℂ] B') ⧸ preNullSubmodule ψ E

/-- Well-defined `B'`-valued inner product on `(E ⊗_ℂ B') / N`. -/
def qInner [CompleteSpace E] :
    PrePushforwardQuot ψ E → PrePushforwardQuot ψ E → B' :=
  Quotient.lift₂ (fun z w => preInner ψ z w) fun z₁ w₁ z₂ w₂ hz hw => by
    have hz' : z₁ - z₂ ∈ preNullSubmodule ψ E := (Submodule.Quotient.eq (preNullSubmodule ψ E)).mp (Quotient.sound hz)
    have hw' : w₁ - w₂ ∈ preNullSubmodule ψ E := (Submodule.Quotient.eq (preNullSubmodule ψ E)).mp (Quotient.sound hw)
    have h1 : preInner ψ z₁ w₁ = preInner ψ z₂ w₁ := by
      have : preInner ψ (z₁ - z₂) w₁ = 0 := preInner_eq_zero_of_mem_left ψ hz' w₁
      rw [sub_eq_add_neg, preInner_add_left, preInner_neg_left] at this
      exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
    have h2 : preInner ψ z₂ w₁ = preInner ψ z₂ w₂ := by
      have : preInner ψ z₂ (w₁ - w₂) = 0 := preInner_eq_zero_of_mem_right ψ z₂ hw'
      rw [sub_eq_add_neg, preInner_add_right, preInner_neg_right] at this
      exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
    exact h1.trans h2

@[simp]
lemma qInner_mk [CompleteSpace E] (z w : E ⊗[ℂ] B') :
    qInner ψ (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) = preInner ψ z w := rfl

/-- Well-defined right `B'`-action on `(E ⊗_ℂ B') / N`. -/
def qRsmul [CompleteSpace E] (b : B') :
    PrePushforwardQuot ψ E →ₗ[ℂ] PrePushforwardQuot ψ E :=
  Submodule.mapQ (preNullSubmodule ψ E) (preNullSubmodule ψ E) (preRsmul b) fun z hz => by
    change preInner ψ (preRsmul b z) (preRsmul b z) = 0
    have hle := preNorm_rsmul_le ψ z b
    have hz0 : preNorm ψ z = 0 := by have hz' : preInner ψ z z = 0 := hz; simp [preNorm, hz']
    rw [hz0, zero_mul] at hle
    exact norm_eq_zero.mp ((Real.sqrt_eq_zero (norm_nonneg _)).mp
      (le_antisymm hle (preNorm_nonneg ψ _)))

@[simp]
lemma qRsmul_mk [CompleteSpace E] (b : B') (z : E ⊗[ℂ] B') :
    qRsmul ψ b (Submodule.Quotient.mk z) = Submodule.Quotient.mk (preRsmul b z) := rfl

noncomputable instance instNormedAddCommGroupPrePushforwardQuot [CompleteSpace E] :
    NormedAddCommGroup (PrePushforwardQuot ψ E) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun q => √‖qInner ψ q q‖
      map_zero' := by
        change √‖qInner ψ (Submodule.Quotient.mk 0) (Submodule.Quotient.mk 0)‖ = 0
        rw [qInner_mk, preInner_zero_left, norm_zero, Real.sqrt_zero]
      add_le' := fun q₁ q₂ => by
        obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        simpa [← Submodule.Quotient.mk_add, preNorm] using preNorm_add_le ψ z₁ z₂
      neg' := fun q => by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change √‖preInner ψ (-z) (-z)‖ = √‖preInner ψ z z‖
        simp [preInner_neg_left, preInner_neg_right]
      eq_zero_of_map_eq_zero' := fun q hq => by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [Submodule.Quotient.mk_eq_zero]
        exact norm_eq_zero.mp ((Real.sqrt_eq_zero (norm_nonneg _)).mp hq) }

lemma preQuot_norm_eq [CompleteSpace E] (q : PrePushforwardQuot ψ E) :
    ‖q‖ = √‖qInner ψ q q‖ := rfl

noncomputable instance instNormedSpacePrePushforwardQuot [CompleteSpace E] :
    NormedSpace ℂ (PrePushforwardQuot ψ E) where
  norm_smul_le c q := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change preNorm ψ (c • z) ≤ ‖c‖ * preNorm ψ z
    exact (preNorm_smul ψ c z).le

lemma norm_qInner_le [CompleteSpace E] (q₁ q₂ : PrePushforwardQuot ψ E) :
    ‖qInner ψ q₁ q₂‖ ≤ ‖q₁‖ * ‖q₂‖ := by
  obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  exact norm_preInner_le ψ z₁ z₂

lemma norm_qRsmul_le [CompleteSpace E] (b : B') (q : PrePushforwardQuot ψ E) :
    ‖qRsmul ψ b q‖ ≤ ‖q‖ * ‖b‖ := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact preNorm_rsmul_le ψ z b

end PrePushforwardInner

/-- Wrapper for the exterior pushforward Hilbert C*-module `E ⊗_ψ B'`, equipped with its
canonical `CStarModule B'ᵐᵒᵖ` structure. -/
def Pushforward (B B' E : Type*)
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
    [CompleteSpace E] (ψ : B →⋆ₙₐ[ℂ] B') :=
  UniformSpace.Completion (PrePushforwardQuot ψ E)

section PushforwardInst

variable (ψ : B →⋆ₙₐ[ℂ] B') [CompleteSpace E]

noncomputable instance instNormedAddCommGroupPushforward :
    NormedAddCommGroup (Pushforward B B' E ψ) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (PrePushforwardQuot ψ E)))

noncomputable instance instNormedSpacePushforward :
    NormedSpace ℂ (Pushforward B B' E ψ) :=
  inferInstanceAs (NormedSpace ℂ (UniformSpace.Completion (PrePushforwardQuot ψ E)))

instance instCompleteSpacePushforward : CompleteSpace (Pushforward B B' E ψ) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (PrePushforwardQuot ψ E)))

/-- Canonical inclusion of `PrePushforwardQuot ψ E` into `Pushforward B B' E ψ`. -/
noncomputable def pushCoe (q : PrePushforwardQuot ψ E) : Pushforward B B' E ψ :=
  (q : UniformSpace.Completion (PrePushforwardQuot ψ E))

/-- Elementary tensor `x ⊗_ψ b'` inside `Pushforward B B' E ψ`. -/
noncomputable def pushTmul (x : E) (b' : B') : Pushforward B B' E ψ :=
  pushCoe ψ (Submodule.Quotient.mk (x ⊗ₜ[ℂ] b'))

lemma pushCoe_add (q₁ q₂ : PrePushforwardQuot ψ E) :
    pushCoe ψ (q₁ + q₂) = pushCoe ψ q₁ + pushCoe ψ q₂ :=
  UniformSpace.Completion.coe_add q₁ q₂

lemma pushCoe_zero : pushCoe (E := E) ψ 0 = 0 := UniformSpace.Completion.coe_zero

lemma pushCoe_smul (c : ℂ) (q : PrePushforwardQuot ψ E) :
    pushCoe ψ (c • q) = c • pushCoe ψ q :=
  UniformSpace.Completion.coe_smul c q

lemma norm_pushCoe (q : PrePushforwardQuot ψ E) : ‖pushCoe ψ q‖ = ‖q‖ :=
  UniformSpace.Completion.norm_coe q

lemma denseRange_pushCoe : DenseRange (pushCoe (E := E) ψ) :=
  UniformSpace.Completion.denseRange_coe

lemma pushforward_induction {P : Pushforward B B' E ψ → Prop}
    (hclosed : IsClosed { x | P x }) (hcoe : ∀ q, P (pushCoe ψ q)) :
    ∀ x, P x := fun x =>
  UniformSpace.Completion.induction_on x hclosed hcoe

lemma pushforward_induction₂ {P : Pushforward B B' E ψ → Pushforward B B' E ψ → Prop}
    (hclosed : IsClosed { p : Pushforward B B' E ψ × Pushforward B B' E ψ | P p.1 p.2 })
    (hcoe : ∀ q₁ q₂, P (pushCoe ψ q₁) (pushCoe ψ q₂)) :
    ∀ x y, P x y := fun x y =>
  UniformSpace.Completion.induction_on₂ x y hclosed hcoe

/-- Step 1 of extending `qInner`: fix `q₁ : PrePushforwardQuot ψ E` and extend in the second slot. -/
noncomputable def pushInnerStep1 (q₁ : PrePushforwardQuot ψ E) :
    Pushforward B B' E ψ → B' :=
  UniformSpace.Completion.extension (fun q₂ : PrePushforwardQuot ψ E => qInner ψ q₁ q₂)

lemma uniformContinuous_qInner_right (q₁ : PrePushforwardQuot ψ E) :
    UniformContinuous (fun q₂ : PrePushforwardQuot ψ E => qInner ψ q₁ q₂) := by
  let L : PrePushforwardQuot ψ E →L[ℂ] B' :=
    LinearMap.mkContinuous
      { toFun := fun q₂ => qInner ψ q₁ q₂
        map_add' := fun a b => by
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
          obtain ⟨w₁, rfl⟩ := Submodule.Quotient.mk_surjective _ a
          obtain ⟨w₂, rfl⟩ := Submodule.Quotient.mk_surjective _ b
          exact preInner_add_right ψ z w₁ w₂
        map_smul' := fun c a => by
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
          obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ a
          exact preInner_smul_right ψ c z w }
      ‖q₁‖ (fun q₂ => norm_qInner_le ψ q₁ q₂)
  exact L.uniformContinuous

lemma pushInnerStep1_coe (q₁ q₂ : PrePushforwardQuot ψ E) :
    pushInnerStep1 ψ q₁ (pushCoe ψ q₂) = qInner ψ q₁ q₂ :=
  UniformSpace.Completion.extension_coe (uniformContinuous_qInner_right ψ q₁) q₂

lemma continuous_pushInnerStep1 (q₁ : PrePushforwardQuot ψ E) :
    Continuous (pushInnerStep1 ψ q₁) :=
  UniformSpace.Completion.continuous_extension

lemma norm_pushInnerStep1_le (q₁ : PrePushforwardQuot ψ E) (y : Pushforward B B' E ψ) :
    ‖pushInnerStep1 ψ q₁ y‖ ≤ ‖q₁‖ * ‖y‖ :=
  pushforward_induction ψ
    (isClosed_le (continuous_pushInnerStep1 ψ q₁).norm (continuous_const.mul continuous_norm))
    (fun q₂ => by change ‖pushInnerStep1 ψ q₁ (pushCoe ψ q₂)‖ ≤ ‖q₁‖ * ‖pushCoe ψ q₂‖; rw [pushInnerStep1_coe, norm_pushCoe]; exact norm_qInner_le ψ q₁ q₂) y

lemma pushInnerStep1_sub_left (q₁ q₂ : PrePushforwardQuot ψ E) (y : Pushforward B B' E ψ) :
    pushInnerStep1 ψ (q₁ - q₂) y = pushInnerStep1 ψ q₁ y - pushInnerStep1 ψ q₂ y :=
  pushforward_induction ψ
    (isClosed_eq (continuous_pushInnerStep1 ψ (q₁ - q₂))
      ((continuous_pushInnerStep1 ψ q₁).sub (continuous_pushInnerStep1 ψ q₂)))
    (fun r => by
      simp only [pushInnerStep1_coe]
      obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ r
      dsimp only [Pi.sub_apply]
      simp only [pushInnerStep1_coe]
      rw [← Submodule.Quotient.mk_sub, qInner_mk, qInner_mk, qInner_mk]
      rw [sub_eq_add_neg, preInner_add_left, preInner_neg_left, ← sub_eq_add_neg]) y

lemma uniformContinuous_pushInnerStep1_star (y : Pushforward B B' E ψ) :
    UniformContinuous (fun q₁ : PrePushforwardQuot ψ E => star (pushInnerStep1 ψ q₁ y)) := by
  refine (LipschitzWith.of_dist_le_mul fun q₁ q₂ => ?_).uniformContinuous (K := ⟨‖y‖, norm_nonneg y⟩)
  rw [dist_eq_norm, dist_eq_norm, ← star_sub, norm_star, ← pushInnerStep1_sub_left]
  exact (norm_pushInnerStep1_le ψ (q₁ - q₂) y).trans (by change ‖q₁ - q₂‖ * ‖y‖ ≤ ‖y‖ * ‖q₁ - q₂‖; rw [mul_comm])

/-- Extended `B'`-valued inner product on `Pushforward B B' E ψ`. -/
noncomputable def pushInner (x y : Pushforward B B' E ψ) : B' :=
  star (UniformSpace.Completion.extension (fun q₁ : PrePushforwardQuot ψ E => star (pushInnerStep1 ψ q₁ y)) x)

private lemma pushInner_coe_left (q₁ : PrePushforwardQuot ψ E) (y : Pushforward B B' E ψ) :
    pushInner ψ (pushCoe ψ q₁) y = pushInnerStep1 ψ q₁ y := by
  change star (UniformSpace.Completion.extension
    (fun q₁ : PrePushforwardQuot ψ E => star (pushInnerStep1 ψ q₁ y))
    (q₁ : UniformSpace.Completion (PrePushforwardQuot ψ E))) = pushInnerStep1 ψ q₁ y
  rw [UniformSpace.Completion.extension_coe (uniformContinuous_pushInnerStep1_star ψ y) q₁,
    star_star]

@[simp]
lemma pushInner_coe (q₁ q₂ : PrePushforwardQuot ψ E) :
    pushInner ψ (pushCoe ψ q₁) (pushCoe ψ q₂) = qInner ψ q₁ q₂ := by
  rw [pushInner_coe_left, pushInnerStep1_coe]

@[simp]
lemma pushInner_tmul (x₁ x₂ : E) (b₁ b₂ : B') :
    pushInner ψ (pushTmul ψ x₁ b₁) (pushTmul ψ x₂ b₂) = star b₁ * ψ (innerR B x₁ x₂) * b₂ := by
  exact (pushInner_coe ψ _ _).trans (preInner_tmul ψ x₁ x₂ b₁ b₂)

private lemma continuous_pushInner_left (y : Pushforward B B' E ψ) :
    Continuous (fun x => pushInner ψ x y) :=
  continuous_star.comp UniformSpace.Completion.continuous_extension

lemma norm_pushInner_le (x y : Pushforward B B' E ψ) :
    ‖pushInner ψ x y‖ ≤ ‖x‖ * ‖y‖ :=
  pushforward_induction ψ
    (isClosed_le (continuous_pushInner_left ψ y).norm (continuous_norm.mul continuous_const))
    (fun q₁ => by
      change ‖pushInner ψ (pushCoe ψ q₁) y‖ ≤ ‖pushCoe ψ q₁‖ * ‖y‖
      rw [pushInner_coe_left, norm_pushCoe]
      exact norm_pushInnerStep1_le ψ q₁ y) x

lemma pushInner_add_left (x₁ x₂ y : Pushforward B B' E ψ) :
    pushInner ψ (x₁ + x₂) y = pushInner ψ x₁ y + pushInner ψ x₂ y := by
  refine pushforward_induction ψ
    (isClosed_eq ((continuous_pushInner_left ψ y).comp (continuous_id.add continuous_const))
      (((continuous_pushInner_left ψ y)).add continuous_const)) ?_ x₁
  intro q₁
  refine pushforward_induction ψ
    (isClosed_eq ((continuous_pushInner_left ψ y).comp (continuous_const.add continuous_id))
      (continuous_const.add (continuous_pushInner_left ψ y))) ?_ x₂
  intro q₂
  dsimp only [Function.comp_apply, Pi.add_apply, id_eq]
  rw [← pushCoe_add, pushInner_coe_left, pushInner_coe_left, pushInner_coe_left]
  refine pushforward_induction ψ
    (isClosed_eq (continuous_pushInnerStep1 ψ (q₁ + q₂))
      ((continuous_pushInnerStep1 ψ q₁).add (continuous_pushInnerStep1 ψ q₂))) ?_ y
  intro r
  change pushInnerStep1 ψ (q₁ + q₂) (pushCoe ψ r) =
    pushInnerStep1 ψ q₁ (pushCoe ψ r) + pushInnerStep1 ψ q₂ (pushCoe ψ r)
  simp only [pushInnerStep1_coe]
  obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ r
  exact preInner_add_left ψ z₁ z₂ w

lemma pushInner_smul_left (c : ℂ) (x y : Pushforward B B' E ψ) :
    pushInner ψ (c • x) y = star c • pushInner ψ x y := by
  refine pushforward_induction ψ
    (isClosed_eq ((continuous_pushInner_left ψ y).comp ((continuous_const (y := c)).smul continuous_id))
      ((continuous_const (y := star c)).smul (continuous_pushInner_left ψ y))) ?_ x
  intro q
  change pushInner ψ (c • pushCoe ψ q) y = star c • pushInner ψ (pushCoe ψ q) y
  rw [← pushCoe_smul, pushInner_coe_left, pushInner_coe_left]
  refine pushforward_induction ψ
    (isClosed_eq (continuous_pushInnerStep1 ψ (c • q))
      ((continuous_const (y := star c)).smul (continuous_pushInnerStep1 ψ q))) ?_ y
  intro r
  change pushInnerStep1 ψ (c • q) (pushCoe ψ r) = star c • pushInnerStep1 ψ q (pushCoe ψ r)
  simp only [pushInnerStep1_coe]
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ r
  exact preInner_smul_left ψ c z w

lemma pushInner_sub_left (x₁ x₂ y : Pushforward B B' E ψ) :
    pushInner ψ (x₁ - x₂) y = pushInner ψ x₁ y - pushInner ψ x₂ y := by
  rw [sub_eq_add_neg, pushInner_add_left,
    show -x₂ = (-1 : ℂ) • x₂ by simp, pushInner_smul_left]
  simp [sub_eq_add_neg]

lemma continuous_pushInner : Continuous (fun p : Pushforward B B' E ψ × Pushforward B B' E ψ =>
    pushInner ψ p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨x₀, y₀⟩ => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := ‖x₀‖ + ‖y₀‖ + 2
  refine ⟨min 1 (ε / (2 * M)), by positivity, fun ⟨x, y⟩ hxy => ?_⟩
  have hx : ‖x - x₀‖ < min 1 (ε / (2 * M)) := by
    have : dist x x₀ ≤ dist (x, y) (x₀, y₀) := by simp [Prod.dist_eq]
    rw [dist_eq_norm] at this; exact this.trans_lt hxy
  have hy : ‖y - y₀‖ < min 1 (ε / (2 * M)) := by
    have : dist y y₀ ≤ dist (x, y) (x₀, y₀) := by simp [Prod.dist_eq]
    rw [dist_eq_norm] at this; exact this.trans_lt hxy
  have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
    have : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by simpa [add_sub_cancel] using norm_add_le x₀ (x - x₀)
    linarith [hx.le.trans (min_le_left _ _)]
  have hdiff : pushInner ψ x y - pushInner ψ x₀ y₀ =
      pushInner ψ (x - x₀) y₀ + pushInner ψ x (y - y₀) := by
    have hadd_r : ∀ a b c : Pushforward B B' E ψ,
        pushInner ψ a (b + c) = pushInner ψ a b + pushInner ψ a c := fun a b c =>
      pushforward_induction ψ
        (isClosed_eq
          ((continuous_pushInner_left ψ (b + c)))
          ((continuous_pushInner_left ψ b).add (continuous_pushInner_left ψ c)))
        (fun q => by
          change pushInner ψ (pushCoe ψ q) (b + c) =
            pushInner ψ (pushCoe ψ q) b + pushInner ψ (pushCoe ψ q) c
          simp only [pushInner_coe_left]
          refine pushforward_induction₂ (P := fun b' c' =>
              pushInnerStep1 ψ q (b' + c') = pushInnerStep1 ψ q b' + pushInnerStep1 ψ q c') ψ ?_ ?_ b c
          · exact isClosed_eq
              ((continuous_pushInnerStep1 ψ q).comp (continuous_fst.add continuous_snd))
              (((continuous_pushInnerStep1 ψ q).comp continuous_fst).add
                ((continuous_pushInnerStep1 ψ q).comp continuous_snd))
          · intro r₁ r₂
            rw [← pushCoe_add, pushInnerStep1_coe, pushInnerStep1_coe, pushInnerStep1_coe]
            obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
            obtain ⟨w₁, rfl⟩ := Submodule.Quotient.mk_surjective _ r₁
            obtain ⟨w₂, rfl⟩ := Submodule.Quotient.mk_surjective _ r₂
            exact preInner_add_right ψ z w₁ w₂) a
    have hsub_r : pushInner ψ x (y - y₀) = pushInner ψ x y - pushInner ψ x y₀ := by
      have h0 : pushInner ψ x 0 = 0 := by
        have := hadd_r x 0 0; rw [add_zero] at this
        exact by simpa [sub_self] using congrArg (fun a => a - pushInner ψ x 0) this.symm
      have hneg : pushInner ψ x (-y₀) = -pushInner ψ x y₀ := by
        have := hadd_r x y₀ (-y₀); rw [add_neg_cancel, h0] at this
        exact eq_neg_of_add_eq_zero_right this.symm
      rw [sub_eq_add_neg, hadd_r, hneg, ← sub_eq_add_neg]
    rw [pushInner_sub_left, hsub_r]; abel
  rw [dist_eq_norm, hdiff]
  calc ‖pushInner ψ (x - x₀) y₀ + pushInner ψ x (y - y₀)‖
      ≤ ‖x - x₀‖ * ‖y₀‖ + ‖x‖ * ‖y - y₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_pushInner_le ψ _ _) (norm_pushInner_le ψ _ _))
    _ < (ε / (2 * M)) * M + M * (ε / (2 * M)) := by
        have h1 : ‖x - x₀‖ < ε / (2 * M) := hx.trans_le (min_le_right _ _)
        have h2 : ‖y - y₀‖ < ε / (2 * M) := hy.trans_le (min_le_right _ _)
        have h1' : ‖x - x₀‖ * ‖y₀‖ < (ε / (2 * M)) * M :=
          calc ‖x - x₀‖ * ‖y₀‖ ≤ ‖x - x₀‖ * M := by gcongr; linarith [norm_nonneg x₀]
            _ < (ε / (2 * M)) * M := by gcongr
        have h2' : ‖x‖ * ‖y - y₀‖ < M * (ε / (2 * M)) :=
          calc ‖x‖ * ‖y - y₀‖ ≤ M * ‖y - y₀‖ := by gcongr; linarith [norm_nonneg y₀]
            _ < M * (ε / (2 * M)) := by gcongr
        linarith
    _ = ε := by have hM : M ≠ 0 := by positivity
                field_simp [hM]; ring

lemma pushInner_star (x y : Pushforward B B' E ψ) :
    star (pushInner ψ x y) = pushInner ψ y x :=
  pushforward_induction₂ (P := fun u v => star (pushInner ψ u v) = pushInner ψ v u) ψ
    (isClosed_eq (continuous_star.comp (continuous_pushInner ψ))
      ((continuous_pushInner ψ).comp (continuous_swap : Continuous (fun p : Pushforward B B' E ψ × Pushforward B B' E ψ => p.swap))))
    (fun q₁ q₂ => by
      simp only [pushInner_coe]
      obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      exact preInner_star ψ z₁ z₂) x y

lemma pushInner_add_right (x y₁ y₂ : Pushforward B B' E ψ) :
    pushInner ψ x (y₁ + y₂) = pushInner ψ x y₁ + pushInner ψ x y₂ := by
  rw [← star_star (pushInner ψ x (y₁ + y₂)), pushInner_star, pushInner_add_left,
    star_add, pushInner_star, pushInner_star]

lemma pushInner_smul_right (c : ℂ) (x y : Pushforward B B' E ψ) :
    pushInner ψ x (c • y) = c • pushInner ψ x y := by
  rw [← star_star (pushInner ψ x (c • y)), pushInner_star, pushInner_smul_left,
    star_smul, star_star, pushInner_star]

lemma pushInner_self_nonneg (x : Pushforward B B' E ψ) : 0 ≤ pushInner ψ x x :=
  pushforward_induction ψ
    (isClosed_le continuous_const ((continuous_pushInner ψ).comp (continuous_id.prodMk continuous_id)))
    (fun q => by
      dsimp only [Function.comp_apply, id_eq]
      rw [pushInner_coe]
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact preInner_self_nonneg ψ z) x

lemma norm_eq_sqrt_norm_pushInner_self (x : Pushforward B B' E ψ) :
    ‖x‖ = √‖pushInner ψ x x‖ :=
  pushforward_induction ψ
    (isClosed_eq continuous_norm
      (Real.continuous_sqrt.comp ((continuous_pushInner ψ).comp (continuous_id.prodMk continuous_id)).norm))
    (fun q => by
      change ‖pushCoe ψ q‖ = √‖pushInner ψ (pushCoe ψ q) (pushCoe ψ q)‖
      rw [norm_pushCoe, pushInner_coe]; rfl) x

private lemma uniformContinuous_qRsmul (b : B') :
    UniformContinuous (fun q : PrePushforwardQuot ψ E => pushCoe ψ (qRsmul ψ b q)) := by
  let L : PrePushforwardQuot ψ E →L[ℂ] Pushforward B B' E ψ :=
    LinearMap.mkContinuous
      { toFun := fun q => pushCoe ψ (qRsmul ψ b q)
        map_add' := fun a c => by rw [map_add, pushCoe_add]
        map_smul' := fun r a => by rw [map_smul, pushCoe_smul]; rfl }
      ‖b‖ (fun q => by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [norm_pushCoe, mul_comm]; exact norm_qRsmul_le ψ b q)
  exact L.uniformContinuous

/-- Extended right `B'`-action on `Pushforward B B' E ψ`. -/
noncomputable def pushRsmul (b : B') (x : Pushforward B B' E ψ) : Pushforward B B' E ψ :=
  UniformSpace.Completion.extension (fun q : PrePushforwardQuot ψ E => pushCoe ψ (qRsmul ψ b q)) x

@[simp]
lemma pushRsmul_coe (b : B') (q : PrePushforwardQuot ψ E) :
    pushRsmul ψ b (pushCoe ψ q) = pushCoe ψ (qRsmul ψ b q) :=
  UniformSpace.Completion.extension_coe (uniformContinuous_qRsmul ψ b) q

@[simp]
lemma pushRsmul_tmul (x : E) (c b : B') :
    pushRsmul ψ b (pushTmul ψ x c) = pushTmul ψ x (c * b) :=
  pushRsmul_coe ψ b _

lemma continuous_pushRsmul (b : B') : Continuous (pushRsmul (E := E) ψ b) :=
  UniformSpace.Completion.continuous_extension

lemma pushRsmul_add_left (b : B') (x y : Pushforward B B' E ψ) :
    pushRsmul ψ b (x + y) = pushRsmul ψ b x + pushRsmul ψ b y :=
  pushforward_induction₂ (P := fun u v : Pushforward B B' E ψ =>
      pushRsmul ψ b (u + v) = pushRsmul ψ b u + pushRsmul ψ b v) ψ
    (isClosed_eq ((continuous_pushRsmul ψ b).comp (continuous_fst.add continuous_snd))
      (((continuous_pushRsmul ψ b).comp continuous_fst).add
        ((continuous_pushRsmul ψ b).comp continuous_snd)))
    (fun q₁ q₂ => by
      rw [← pushCoe_add, pushRsmul_coe, pushRsmul_coe, pushRsmul_coe, map_add, pushCoe_add]) x y

lemma pushRsmul_smul_left (b : B') (c : ℂ) (x : Pushforward B B' E ψ) :
    pushRsmul ψ b (c • x) = c • pushRsmul ψ b x :=
  pushforward_induction (P := fun u : Pushforward B B' E ψ =>
      pushRsmul ψ b (c • u) = c • pushRsmul ψ b u) ψ
    (isClosed_eq ((continuous_pushRsmul ψ b).comp ((continuous_const (y := c)).smul continuous_id))
      ((continuous_const (y := c)).smul (continuous_pushRsmul ψ b)))
    (fun q => by
      rw [← pushCoe_smul, pushRsmul_coe, pushRsmul_coe, map_smul, pushCoe_smul]) x

lemma pushInner_rsmul_right (x y : Pushforward B B' E ψ) (b : B') :
    pushInner ψ x (pushRsmul ψ b y) = pushInner ψ x y * b :=
  pushforward_induction₂ (P := fun u v : Pushforward B B' E ψ =>
      pushInner ψ u (pushRsmul ψ b v) = pushInner ψ u v * b) ψ
    (isClosed_eq
      ((continuous_pushInner ψ).comp (continuous_fst.prodMk ((continuous_pushRsmul ψ b).comp continuous_snd)))
      ((continuous_pushInner ψ).mul (continuous_const (y := b))))
    (fun q₁ q₂ => by
      rw [pushRsmul_coe, pushInner_coe, pushInner_coe]
      obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      exact preInner_rsmul_right ψ z₁ z₂ b) x y

noncomputable instance instSMulPushforward : SMul B'ᵐᵒᵖ (Pushforward B B' E ψ) where
  smul b x := pushRsmul ψ b.unop x

noncomputable instance instInnerPushforward : Inner B'ᵐᵒᵖ (Pushforward B B' E ψ) where
  inner x y := MulOpposite.op (pushInner ψ x y)

noncomputable instance instCStarModulePushforward :
    CStarModule B'ᵐᵒᵖ (Pushforward B B' E ψ) where
  inner_add_right := fun {x y z} => congrArg MulOpposite.op (pushInner_add_right ψ x y z)
  inner_self_nonneg := fun {x} => pushInner_self_nonneg ψ x
  inner_self := fun {x} => by
    constructor
    · intro h
      have h' : pushInner ψ x x = 0 := congrArg MulOpposite.unop h
      exact norm_eq_zero.mp (by rw [norm_eq_sqrt_norm_pushInner_self ψ x, h', norm_zero, Real.sqrt_zero])
    · rintro rfl
      have h0 : pushInner ψ (0 : Pushforward B B' E ψ) 0 = 0 := by
        have := pushInner_smul_right ψ 0 (0 : Pushforward B B' E ψ) 0
        simpa using this
      exact congrArg MulOpposite.op h0
  inner_op_smul_right := fun {a x y} => congrArg MulOpposite.op (pushInner_rsmul_right ψ x y a.unop)
  inner_smul_right_complex := fun {z x y} => congrArg MulOpposite.op (pushInner_smul_right ψ z x y)
  star_inner := fun x y => congrArg MulOpposite.op (pushInner_star ψ x y)
  norm_eq_sqrt_norm_inner_self := fun x => norm_eq_sqrt_norm_pushInner_self ψ x

@[simp]
lemma innerR_pushforward (x y : Pushforward B B' E ψ) :
    innerR B' x y = pushInner ψ x y := rfl

@[simp]
lemma rsmul_pushforward (x : Pushforward B B' E ψ) (b : B') :
    rsmul x b = pushRsmul ψ b x := rfl

lemma pushTmul_rsmul_eq (x : E) (b : B) (b' : B') :
    pushTmul ψ (rsmul x b) b' = pushTmul ψ x (ψ b * b') := by
  refine (norm_eq_zero.mp ?_) |> sub_eq_zero.mp
  rw [norm_eq_sqrt_norm_pushInner_self]
  have h : pushInner ψ (pushTmul ψ (rsmul x b) b' - pushTmul ψ x (ψ b * b'))
      (pushTmul ψ (rsmul x b) b' - pushTmul ψ x (ψ b * b')) = 0 := by
    simp only [sub_eq_add_neg, pushInner_add_left, pushInner_add_right,
      show ∀ u v : Pushforward B B' E ψ, pushInner ψ (-u) v = -pushInner ψ u v from fun u v => by
        rw [show -u = (-1 : ℂ) • u by simp, pushInner_smul_left]; simp,
      show ∀ u v : Pushforward B B' E ψ, pushInner ψ u (-v) = -pushInner ψ u v from fun u v => by
        rw [show -v = (-1 : ℂ) • v by simp, pushInner_smul_right]; simp,
      pushInner_tmul, innerR_rsmul_left, innerR_rsmul_right, map_mul, map_star, star_mul]
    simp only [mul_assoc]; abel
  rw [h, norm_zero, Real.sqrt_zero]

lemma pushTmul_add_left (x₁ x₂ : E) (b' : B') :
    pushTmul ψ (x₁ + x₂) b' = pushTmul ψ x₁ b' + pushTmul ψ x₂ b' := by
  simp only [pushTmul, TensorProduct.add_tmul, Submodule.Quotient.mk_add, pushCoe_add]

lemma pushTmul_add_right (x : E) (b₁ b₂ : B') :
    pushTmul ψ x (b₁ + b₂) = pushTmul ψ x b₁ + pushTmul ψ x b₂ := by
  simp only [pushTmul, TensorProduct.tmul_add, Submodule.Quotient.mk_add, pushCoe_add]

lemma pushTmul_smul_left (c : ℂ) (x : E) (b' : B') :
    pushTmul ψ (c • x) b' = c • pushTmul ψ x b' := by
  rw [pushTmul, pushTmul, ← TensorProduct.smul_tmul', Submodule.Quotient.mk_smul, pushCoe_smul]

lemma pushTmul_smul_right (c : ℂ) (x : E) (b' : B') :
    pushTmul ψ x (c • b') = c • pushTmul ψ x b' := by
  simp only [pushTmul, TensorProduct.tmul_smul, Submodule.Quotient.mk_smul, pushCoe_smul]

lemma pushTmul_zero_left (b' : B') : pushTmul ψ (0 : E) b' = 0 := by
  simp [pushTmul, pushCoe_zero]

lemma pushTmul_zero_right (x : E) : pushTmul ψ x (0 : B') = 0 := by
  simp [pushTmul, pushCoe_zero]

lemma norm_pushTmul_le (x : E) (b' : B') :
    ‖pushTmul ψ x b'‖ ≤ ‖x‖ * ‖b'‖ := by
  have hsq : ‖pushTmul ψ x b'‖ ^ 2 ≤ (‖x‖ * ‖b'‖) ^ 2 := by
    rw [norm_sq_eq_norm_innerR_self (B := B'), innerR_pushforward, pushInner_tmul]
    calc ‖star b' * ψ (innerR B x x) * b'‖
        ≤ ‖star b'‖ * ‖ψ (innerR B x x)‖ * ‖b'‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖b'‖ * ‖innerR B x x‖ * ‖b'‖ := by
          rw [norm_star]; gcongr
          exact NonUnitalStarAlgHom.norm_apply_le ψ _
      _ = ‖x‖ ^ 2 * ‖b'‖ ^ 2 := by rw [norm_sq_eq_norm_innerR_self (B := B)]; ring
      _ = (‖x‖ * ‖b'‖) ^ 2 := by ring
  nlinarith [norm_nonneg (pushTmul ψ x b'), mul_nonneg (norm_nonneg x) (norm_nonneg b')]

lemma dense_span_pushTmul :
    Dense (Submodule.span ℂ { z : Pushforward B B' E ψ | ∃ (x : E) (b' : B'), z = pushTmul ψ x b' } :
      Set (Pushforward B B' E ψ)) := by
  let S := Submodule.span ℂ { z : Pushforward B B' E ψ | ∃ (x : E) (b' : B'), z = pushTmul ψ x b' }
  have hcoe : ∀ q : PrePushforwardQuot ψ E, pushCoe ψ q ∈ S := fun q => by
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    induction t using TensorProduct.inductionOn with
    | tmul x b' => exact Submodule.subset_span ⟨x, b', rfl⟩
    | add t₁ t₂ ih₁ ih₂ => rw [Submodule.Quotient.mk_add, pushCoe_add]; exact S.add_mem ih₁ ih₂
  intro z
  exact closure_mono (by rintro _ ⟨q, rfl⟩; exact hcoe q) (denseRange_pushCoe ψ z)

/-- Countable generation is preserved by pushforward into any σ-unital C*-algebra `B'`. -/
lemma countablyGenerated_pushforward [IsSigmaUnital B'] (hE : CountablyGenerated B E) :
    CountablyGenerated B' (Pushforward B B' E ψ) := by
  obtain ⟨g, hg⟩ := hE
  obtain ⟨h, hh⟩ := IsSigmaUnital.out (B := B')
  let gen : ℕ → Pushforward B B' E ψ := fun k => pushTmul ψ (g k.unpair.1) (h k.unpair.2)
  refine ⟨gen, ?_⟩
  let S := Submodule.span ℂ
    { z : Pushforward B B' E ψ | ∃ (k : ℕ) (b' : B'), z = rsmul (gen k) b' }
  have htmul_mem : ∀ (x : E) (b' : B'), pushTmul ψ x b' ∈ closure (S : Set _) := fun x b' => by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨u, hu, hdu⟩ := Metric.mem_closure_iff.mp (hg x) (ε / (2 * (‖b'‖ + 1))) (by positivity)
    rw [dist_eq_norm] at hdu
    have h1 : ‖pushTmul ψ x b' - pushTmul ψ u b'‖ < ε / 2 := by
      have : pushTmul ψ x b' - pushTmul ψ u b' = pushTmul ψ (x - u) b' := by
        rw [sub_eq_add_neg, show x - u = x + (-1 : ℂ) • u by simp [sub_eq_add_neg],
          pushTmul_add_left, pushTmul_smul_left]; simp
      rw [this]
      calc ‖pushTmul ψ (x - u) b'‖ ≤ ‖x - u‖ * ‖b'‖ := norm_pushTmul_le ψ _ _
        _ < (ε / (2 * (‖b'‖ + 1))) * (‖b'‖ + 1) :=
            (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans_lt
              (mul_lt_mul_of_pos_right hdu (by positivity))
        _ = ε / 2 := by field_simp
    have hu_mem : pushTmul ψ u b' ∈ closure (S : Set _) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨n, b, rfl⟩
        rw [pushTmul_rsmul_eq]
        rw [Metric.mem_closure_iff]
        intro δ hδ
        obtain ⟨v, hv, hdv⟩ := Metric.mem_closure_iff.mp (hh (ψ b * b'))
          (δ / (‖g n‖ + 1)) (by positivity)
        rw [dist_eq_norm] at hdv
        have hv_mem : pushTmul ψ (g n) v ∈ S := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨m, c, rfl⟩
            refine Submodule.subset_span ⟨Nat.pair n m, c, ?_⟩
            change pushTmul ψ (g n) (h m * c) = pushRsmul ψ c (pushTmul ψ (g (Nat.pair n m).unpair.1) (h (Nat.pair n m).unpair.2))
            rw [Nat.unpair_pair, pushRsmul_tmul]
          · rw [pushTmul_zero_right]; exact S.zero_mem
          · intro a₁ a₂ _ _ ha₁ ha₂; rw [pushTmul_add_right]; exact S.add_mem ha₁ ha₂
          · intro r a _ ha; rw [pushTmul_smul_right]; exact S.smul_mem r ha
        refine ⟨pushTmul ψ (g n) v, hv_mem, ?_⟩
        rw [dist_eq_norm]
        have : pushTmul ψ (g n) (ψ b * b') - pushTmul ψ (g n) v =
            pushTmul ψ (g n) (ψ b * b' - v) := by
          rw [sub_eq_add_neg, show ψ b * b' - v = ψ b * b' + (-1 : ℂ) • v by simp [sub_eq_add_neg],
            pushTmul_add_right, pushTmul_smul_right]; simp
        rw [this]
        calc ‖pushTmul ψ (g n) (ψ b * b' - v)‖ ≤ ‖g n‖ * ‖ψ b * b' - v‖ := norm_pushTmul_le ψ _ _
          _ < (‖g n‖ + 1) * (δ / (‖g n‖ + 1)) := by
              nlinarith [norm_nonneg (g n), norm_nonneg (ψ b * b' - v)]
          _ = δ := by field_simp
      · rw [pushTmul_zero_left]; exact subset_closure S.zero_mem
      · intro a₁ a₂ _ _ ha₁ ha₂
        rw [pushTmul_add_left]
        exact S.topologicalClosure.add_mem ha₁ ha₂
      · intro r a _ ha
        rw [pushTmul_smul_left]
        exact S.topologicalClosure.smul_mem r ha
    obtain ⟨w, hw, hdw⟩ := Metric.mem_closure_iff.mp hu_mem (ε / 2) (by linarith)
    refine ⟨w, hw, ?_⟩
    rw [dist_eq_norm] at hdw ⊢
    calc ‖pushTmul ψ x b' - w‖
        ≤ ‖pushTmul ψ x b' - pushTmul ψ u b'‖ + ‖pushTmul ψ u b' - w‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (pushTmul ψ x b' - pushTmul ψ u b') (pushTmul ψ u b' - w)
      _ < ε / 2 + ε / 2 := add_lt_add h1 hdw
      _ = ε := add_halves ε
  have hspan : (Submodule.span ℂ { z : Pushforward B B' E ψ | ∃ (x : E) (b' : B'), z = pushTmul ψ x b' } :
      Set (Pushforward B B' E ψ)) ⊆ closure (S : Set (Pushforward B B' E ψ)) := fun z hz => by
    refine Submodule.span_induction
      (s := { z : Pushforward B B' E ψ | ∃ (x : E) (b' : B'), z = pushTmul ψ x b' })
      (p := fun z _ => z ∈ closure (S : Set (Pushforward B B' E ψ)))
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, b', rfl⟩; exact htmul_mem x b'
    · exact subset_closure S.zero_mem
    · intro a₁ a₂ _ _ ha₁ ha₂; exact S.topologicalClosure.add_mem ha₁ ha₂
    · intro r a _ ha; exact S.topologicalClosure.smul_mem r ha
  intro z
  have := closure_mono hspan (dense_span_pushTmul ψ z)
  rwa [closure_closure] at this

/-! ### Functoriality of `Pushforward` on adjointable and compact operators -/

noncomputable def prePushOp [CompleteSpace F] (T : Adjointable B E F) :
    E ⊗[ℂ] B' →ₗ[ℂ] F ⊗[ℂ] B' :=
  TensorProduct.map T.toLinearMap LinearMap.id

private lemma preNorm_prePushOp_le [CompleteSpace F] (T : Adjointable B E F) (z : E ⊗[ℂ] B') :
    preNorm ψ (prePushOp T z) ≤ ‖T‖ * preNorm ψ z := by
  obtain ⟨n, x, b, rfl⟩ := exists_fin_rep_tensor z
  have hmap : prePushOp T (∑ i : Fin n, x i ⊗ₜ[ℂ] b i) = ∑ i : Fin n, T (x i) ⊗ₜ[ℂ] b i := by
    rw [map_sum]; rfl
  have hle := gram_op_le_norm_sq ψ T x b
  have h1 : preInner ψ (∑ i : Fin n, T (x i) ⊗ₜ[ℂ] b i) (∑ i : Fin n, T (x i) ⊗ₜ[ℂ] b i) =
      ∑ i : Fin n, ∑ j : Fin n, star (b i) * ψ (innerR B (T.toFun (x i)) (T.toFun (x j))) * b j := by
    rw [preInner_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [preInner_sum_right]
    exact Finset.sum_congr rfl fun j _ => preInner_tmul ψ _ _ _ _
  have h2 : preInner ψ (∑ i : Fin n, x i ⊗ₜ[ℂ] b i) (∑ i : Fin n, x i ⊗ₜ[ℂ] b i) =
      ∑ i : Fin n, ∑ j : Fin n, star (b i) * ψ (innerR B (x i) (x j)) * b j := by
    rw [preInner_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [preInner_sum_right]
    exact Finset.sum_congr rfl fun j _ => preInner_tmul ψ _ _ _ _
  rw [← h1, ← h2] at hle
  rw [hmap]
  have hnorm : ‖preInner ψ (∑ i : Fin n, T (x i) ⊗ₜ[ℂ] b i) (∑ i : Fin n, T (x i) ⊗ₜ[ℂ] b i)‖ ≤
      (‖T‖ * preNorm ψ (∑ i : Fin n, x i ⊗ₜ[ℂ] b i)) ^ 2 := by
    calc ‖preInner ψ (∑ i : Fin n, T (x i) ⊗ₜ[ℂ] b i) (∑ i : Fin n, T (x i) ⊗ₜ[ℂ] b i)‖
        ≤ ‖(‖T‖ ^ 2) • preInner ψ (∑ i : Fin n, x i ⊗ₜ[ℂ] b i) (∑ i : Fin n, x i ⊗ₜ[ℂ] b i)‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (preInner_self_nonneg ψ _)
      _ = ‖T‖ ^ 2 * ‖preInner ψ (∑ i : Fin n, x i ⊗ₜ[ℂ] b i) (∑ i : Fin n, x i ⊗ₜ[ℂ] b i)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ‖T‖)]
      _ = (‖T‖ * preNorm ψ (∑ i : Fin n, x i ⊗ₜ[ℂ] b i)) ^ 2 := by
          simp only [preNorm, mul_pow, Real.sq_sqrt (norm_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (norm_nonneg T) (preNorm_nonneg ψ _), hnorm⟩

noncomputable def prePushOpQuot [CompleteSpace F] (T : Adjointable B E F) :
    PrePushforwardQuot ψ E →ₗ[ℂ] PrePushforwardQuot ψ F :=
  Submodule.mapQ (preNullSubmodule ψ E) (preNullSubmodule ψ F) (prePushOp T) fun z hz => by
    change preInner ψ (prePushOp T z) (prePushOp T z) = 0
    have hle := preNorm_prePushOp_le ψ T z
    have hz' : preInner ψ z z = 0 := hz
    have hz0 : preNorm ψ z = 0 := by simp [preNorm, hz']
    rw [hz0, mul_zero] at hle
    exact norm_eq_zero.mp ((Real.sqrt_eq_zero (norm_nonneg _)).mp
      (le_antisymm hle (preNorm_nonneg ψ _)))

lemma uniformContinuous_prePushOpQuot [CompleteSpace F] (T : Adjointable B E F) :
    UniformContinuous (fun q : PrePushforwardQuot ψ E => pushCoe ψ (prePushOpQuot ψ T q)) :=
  (LinearMap.mkContinuous
    ({ toFun := fun q => pushCoe ψ (prePushOpQuot ψ T q)
       map_add' := fun a b => by rw [map_add, pushCoe_add]
       map_smul' := fun c a => by
         change pushCoe ψ (prePushOpQuot ψ T (c • a)) = c • pushCoe ψ (prePushOpQuot ψ T a)
         rw [map_smul, pushCoe_smul] } : PrePushforwardQuot ψ E →ₗ[ℂ] Pushforward B B' F ψ)
    ‖T‖ (fun q => by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change ‖pushCoe ψ (prePushOpQuot ψ T (Submodule.Quotient.mk z))‖ ≤ ‖T‖ * ‖Submodule.Quotient.mk z‖
      rw [norm_pushCoe]
      exact preNorm_prePushOp_le ψ T z)).uniformContinuous

noncomputable def pushforwardOpFun [CompleteSpace F] (T : Adjointable B E F) :
    Pushforward B B' E ψ → Pushforward B B' F ψ :=
  UniformSpace.Completion.extension (fun q => pushCoe ψ (prePushOpQuot ψ T q))

lemma pushforwardOpFun_coe [CompleteSpace F] (T : Adjointable B E F)
    (q : PrePushforwardQuot ψ E) :
    pushforwardOpFun ψ T (pushCoe ψ q) = pushCoe ψ (prePushOpQuot ψ T q) :=
  UniformSpace.Completion.extension_coe (uniformContinuous_prePushOpQuot ψ T) q

lemma pushforwardOpFun_tmul [CompleteSpace F] (T : Adjointable B E F) (x : E) (b' : B') :
    pushforwardOpFun ψ T (pushTmul ψ x b') = pushTmul ψ (T x) b' :=
  pushforwardOpFun_coe ψ T (Submodule.Quotient.mk (x ⊗ₜ[ℂ] b'))

lemma continuous_pushforwardOpFun [CompleteSpace F] (T : Adjointable B E F) :
    Continuous (pushforwardOpFun ψ T) :=
  UniformSpace.Completion.continuous_extension

lemma pushforwardOpFun_add [CompleteSpace F] (T : Adjointable B E F)
    (x y : Pushforward B B' E ψ) :
    pushforwardOpFun ψ T (x + y) = pushforwardOpFun ψ T x + pushforwardOpFun ψ T y :=
  pushforward_induction₂ (P := fun u v : Pushforward B B' E ψ =>
      pushforwardOpFun ψ T (u + v) = pushforwardOpFun ψ T u + pushforwardOpFun ψ T v) ψ
    (isClosed_eq ((continuous_pushforwardOpFun ψ T).comp (continuous_fst.add continuous_snd))
      (((continuous_pushforwardOpFun ψ T).comp continuous_fst).add
        ((continuous_pushforwardOpFun ψ T).comp continuous_snd)))
    (fun q₁ q₂ => by
      rw [← pushCoe_add, pushforwardOpFun_coe, pushforwardOpFun_coe, pushforwardOpFun_coe,
        map_add, pushCoe_add]) x y

lemma pushforwardOpFun_smul [CompleteSpace F] (T : Adjointable B E F)
    (c : ℂ) (x : Pushforward B B' E ψ) :
    pushforwardOpFun ψ T (c • x) = c • pushforwardOpFun ψ T x :=
  pushforward_induction (P := fun u : Pushforward B B' E ψ =>
      pushforwardOpFun ψ T (c • u) = c • pushforwardOpFun ψ T u) ψ
    (isClosed_eq ((continuous_pushforwardOpFun ψ T).comp ((continuous_const (y := c)).smul continuous_id))
      ((continuous_const (y := c)).smul (continuous_pushforwardOpFun ψ T)))
    (fun q => by
      rw [← pushCoe_smul, pushforwardOpFun_coe, pushforwardOpFun_coe, map_smul, pushCoe_smul]) x

lemma pushforwardOpFun_zero [CompleteSpace F] (T : Adjointable B E F) :
    pushforwardOpFun ψ T 0 = 0 := by
  simpa using pushforwardOpFun_smul ψ T 0 0

lemma pushforward_eq_of_coe {G : Type*} [TopologicalSpace G] [T2Space G]
    {f g : Pushforward B B' E ψ → G} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ q : PrePushforwardQuot ψ E, f (pushCoe ψ q) = g (pushCoe ψ q)) : f = g :=
  funext fun x => UniformSpace.Completion.induction_on x (isClosed_eq hf hg) h

lemma pushforwardOp_inner_map_left [CompleteSpace F] (T : Adjointable B E F)
    (x : Pushforward B B' E ψ) (y : Pushforward B B' F ψ) :
    pushInner ψ (pushforwardOpFun ψ T x) y = pushInner ψ x (pushforwardOpFun ψ T.adj y) := by
  have hq : ∀ (q₁ : PrePushforwardQuot ψ E) (q₂ : PrePushforwardQuot ψ F),
      pushInner ψ (pushforwardOpFun ψ T (pushCoe ψ q₁)) (pushCoe ψ q₂) =
        pushInner ψ (pushCoe ψ q₁) (pushforwardOpFun ψ T.adj (pushCoe ψ q₂)) := fun q₁ q₂ => by
    obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    induction z₁ using TensorProduct.inductionOn with
    | add a₁ a₂ ih₁ ih₂ =>
      rw [Submodule.Quotient.mk_add, pushCoe_add, pushforwardOpFun_add,
        pushInner_add_left, pushInner_add_left, ih₁, ih₂]
    | tmul x₁ b₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | add c₁ c₂ ih₁ ih₂ =>
        rw [Submodule.Quotient.mk_add, pushCoe_add, pushforwardOpFun_add,
          pushInner_add_right, pushInner_add_right, ih₁, ih₂]
      | tmul x₂ b₂ =>
        rw [show pushCoe ψ (Submodule.Quotient.mk (x₁ ⊗ₜ[ℂ] b₁)) = pushTmul ψ x₁ b₁ from rfl,
          show pushCoe ψ (Submodule.Quotient.mk (x₂ ⊗ₜ[ℂ] b₂)) = pushTmul ψ x₂ b₂ from rfl,
          pushforwardOpFun_tmul, pushforwardOpFun_tmul, pushInner_tmul, pushInner_tmul,
          show T.adj.toFun x₂ = T.adjointFun x₂ from rfl, T.inner_map_left]
  have hstep1 : ∀ (q₁ : PrePushforwardQuot ψ E) (v : Pushforward B B' F ψ),
      pushInner ψ (pushforwardOpFun ψ T (pushCoe ψ q₁)) v =
        pushInner ψ (pushCoe ψ q₁) (pushforwardOpFun ψ T.adj v) := fun q₁ =>
    congrFun (pushforward_eq_of_coe (E := F) ψ
      ((continuous_pushInner (E := F) ψ).comp (Continuous.prodMk continuous_const continuous_id))
      ((continuous_pushInner (E := E) ψ).comp (Continuous.prodMk continuous_const (continuous_pushforwardOpFun ψ T.adj)))
      (hq q₁))
  exact congrFun (pushforward_eq_of_coe (E := E) ψ
    ((continuous_pushInner (E := F) ψ).comp (Continuous.prodMk (continuous_pushforwardOpFun ψ T) continuous_const))
    ((continuous_pushInner (E := E) ψ).comp (Continuous.prodMk continuous_id continuous_const))
    (fun q₁ => hstep1 q₁ y)) x

/-- Exterior pushforward `T ⊗_ψ 1 : Adjointable B' (Pushforward B B' E ψ) (Pushforward B B' F ψ)`. -/
noncomputable def pushforwardOp [CompleteSpace F] (T : Adjointable B E F) :
    Adjointable B' (Pushforward B B' E ψ) (Pushforward B B' F ψ) where
  toFun := pushforwardOpFun ψ T
  adjointFun := pushforwardOpFun ψ T.adj
  inner_map_left := pushforwardOp_inner_map_left ψ T

@[simp]
lemma pushforwardOp_tmul [CompleteSpace F] (T : Adjointable B E F) (x : E) (b' : B') :
    pushforwardOp ψ T (pushTmul ψ x b') = pushTmul ψ (T x) b' :=
  pushforwardOpFun_tmul ψ T x b'

lemma adjointable_ext_pushforward {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul B'ᵐᵒᵖ G] [CStarModule B'ᵐᵒᵖ G] [CompleteSpace G]
    {S T : Adjointable B' (Pushforward B B' E ψ) G}
    (h : ∀ (x : E) (b' : B'), S (pushTmul ψ x b') = T (pushTmul ψ x b')) : S = T := by
  refine Adjointable.ext fun z => ?_
  have hcl : IsClosed { w : Pushforward B B' E ψ | S w = T w } :=
    isClosed_eq
      (AddMonoidHomClass.continuous_of_bound S.toLinearMap.toAddMonoidHom ‖S‖ (Adjointable.opNorm_apply_le S))
      (AddMonoidHomClass.continuous_of_bound T.toLinearMap.toAddMonoidHom ‖T‖ (Adjointable.opNorm_apply_le T))
  refine pushforward_induction ψ hcl (fun q => ?_) z
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  induction u using TensorProduct.inductionOn with
  | tmul x b' => exact h x b'
  | add t₁ t₂ ih₁ ih₂ =>
    rw [Submodule.Quotient.mk_add, pushCoe_add, S.map_add, T.map_add, ih₁, ih₂]

lemma pushforwardOp_ext [CompleteSpace F]
    {S T : Adjointable B' (Pushforward B B' E ψ) (Pushforward B B' F ψ)}
    (h : ∀ (x : E) (b' : B'), S (pushTmul ψ x b') = T (pushTmul ψ x b')) : S = T := by
  refine Adjointable.ext fun z => ?_
  have hcl : IsClosed { w : Pushforward B B' E ψ | S w = T w } :=
    isClosed_eq
      (AddMonoidHomClass.continuous_of_bound S.toLinearMap.toAddMonoidHom ‖S‖ (Adjointable.opNorm_apply_le S))
      (AddMonoidHomClass.continuous_of_bound T.toLinearMap.toAddMonoidHom ‖T‖ (Adjointable.opNorm_apply_le T))
  refine pushforward_induction ψ hcl (fun q => ?_) z
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  induction t using TensorProduct.inductionOn with
  | tmul x b' => exact h x b'
  | add t₁ t₂ ih₁ ih₂ =>
    rw [Submodule.Quotient.mk_add, pushCoe_add, S.map_add, T.map_add, ih₁, ih₂]

lemma norm_pushforwardOp_le [CompleteSpace F] (T : Adjointable B E F) :
    ‖pushforwardOp ψ T‖ ≤ ‖T‖ := by
  refine (Adjointable.norm_le_iff (norm_nonneg T)).mpr fun x => ?_
  refine pushforward_induction ψ
    (isClosed_le (continuous_pushforwardOpFun ψ T).norm (continuous_const.mul continuous_norm))
    (fun q => by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change ‖pushforwardOpFun ψ T (pushCoe ψ (Submodule.Quotient.mk z))‖ ≤ _
      dsimp only [Pi.mul_apply]
      rw [pushforwardOpFun_coe, norm_pushCoe, norm_pushCoe]
      exact preNorm_prePushOp_le ψ T z) x

@[simp]
lemma pushforwardOp_id :
    pushforwardOp ψ (Adjointable.id B E) = Adjointable.id B' (Pushforward B B' E ψ) :=
  pushforwardOp_ext ψ fun x b' => by simp

lemma pushforwardOp_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G] [CompleteSpace F] [CompleteSpace G]
    (S : Adjointable B F G) (T : Adjointable B E F) :
    pushforwardOp ψ (S.comp T) = (pushforwardOp ψ S).comp (pushforwardOp ψ T) :=
  pushforwardOp_ext ψ fun x b' => by simp

lemma pushforwardOp_add [CompleteSpace F] (S T : Adjointable B E F) :
    pushforwardOp ψ (S + T) = pushforwardOp ψ S + pushforwardOp ψ T :=
  pushforwardOp_ext ψ fun x b' => by
    rw [pushforwardOp_tmul]
    change pushTmul ψ (S x + T x) b' = pushforwardOp ψ S (pushTmul ψ x b') + pushforwardOp ψ T (pushTmul ψ x b')
    rw [pushforwardOp_tmul, pushforwardOp_tmul, pushTmul_add_left]

lemma pushforwardOp_sub [CompleteSpace F] (S T : Adjointable B E F) :
    pushforwardOp ψ (S - T) = pushforwardOp ψ S - pushforwardOp ψ T :=
  pushforwardOp_ext ψ fun x b' => by
    rw [pushforwardOp_tmul]
    change pushTmul ψ (S x - T x) b' = pushforwardOp ψ S (pushTmul ψ x b') - pushforwardOp ψ T (pushTmul ψ x b')
    rw [pushforwardOp_tmul, pushforwardOp_tmul, sub_eq_add_neg,
      show S x + -T x = S x + (-1 : ℂ) • T x by simp, pushTmul_add_left, pushTmul_smul_left]
    simp [sub_eq_add_neg]

lemma pushforwardOp_smul [CompleteSpace F] (c : ℂ) (T : Adjointable B E F) :
    pushforwardOp ψ (c • T) = c • pushforwardOp ψ T :=
  pushforwardOp_ext ψ fun x b' => by
    rw [pushforwardOp_tmul]
    change pushTmul ψ (c • T x) b' = c • pushforwardOp ψ T (pushTmul ψ x b')
    rw [pushforwardOp_tmul, pushTmul_smul_left]

lemma pushforwardOp_adj [CompleteSpace F] (T : Adjointable B E F) :
    pushforwardOp ψ T.adj = (pushforwardOp ψ T).adj :=
  Adjointable.ext fun _ => rfl

lemma pushforwardOp_zero [CompleteSpace F] :
    pushforwardOp ψ (0 : Adjointable B E F) = 0 :=
  pushforwardOp_ext ψ fun x b' => by simp [pushTmul_zero_left]

/-- Exact formula for pushforward of a rank-one operator on right-multiplied vectors. -/
lemma pushforwardOp_rankOne_rsmul (x y : E) (e d : B) :
    pushforwardOp ψ (rankOne (B := B) (rsmul x e) (rsmul y d)) =
      rankOne (B := B') (pushTmul ψ x (ψ e)) (pushTmul ψ y (ψ d)) := by
  refine pushforwardOp_ext ψ fun z b' => ?_
  rw [pushforwardOp_tmul]
  change pushTmul ψ (rsmul (rsmul x e) (innerR B (rsmul y d) z)) b' =
    pushRsmul ψ (pushInner ψ (pushTmul ψ y (ψ d)) (pushTmul ψ z b')) (pushTmul ψ x (ψ e))
  rw [rsmul_mul, pushTmul_rsmul_eq, pushRsmul_tmul, pushInner_tmul, innerR_rsmul_left]
  simp only [map_mul, map_star, mul_assoc]

omit [CompleteSpace E] in
private lemma pushforwardOp_rankOne_sub_approx (x y x' y' : E) :
    rankOne (B := B) x y - rankOne (B := B) x' y' =
      rankOne (B := B) (x - x') y + rankOne (B := B) x' (y - y') :=
  Adjointable.ext fun z => by
    change rsmul x (innerR B y z) - rsmul x' (innerR B y' z) =
      rsmul (x - x') (innerR B y z) + rsmul x' (innerR B (y - y') z)
    rw [rsmul_sub_left, innerR_sub_left, rsmul_sub_right]
    abel

private lemma pushforwardOp_rankOne_mem_compact (x y : E) :
    pushforwardOp ψ (rankOne (B := B) x y) ∈ compactClosedStarIdeal B' (Pushforward B B' E ψ) := by
  rw [mem_compact_iff, Metric.mem_closure_iff]
  intro ε hε
  have hy_pos : 0 < ‖y‖ + 1 := by linarith [norm_nonneg y]
  obtain ⟨ke, hke⟩ := Metric.tendsto_atTop.mp (tendsto_rsmul_self_approx (B := B) x)
    (ε / (2 * (‖y‖ + 1))) (div_pos hε (mul_pos (by norm_num) hy_pos))
  let e : B := cfcₙ (fun t : ℝ => t / (t + ((ke + 1 : ℕ) : ℝ)⁻¹)) (innerR B x x)
  have h1 : ‖x - rsmul x e‖ < ε / (2 * (‖y‖ + 1)) := by
    simpa [dist_eq_norm, norm_sub_rev, e] using hke ke (le_refl ke)
  have hxe_pos : 0 < ‖rsmul x e‖ + 1 := by linarith [norm_nonneg (rsmul x e)]
  obtain ⟨kd, hkd⟩ := Metric.tendsto_atTop.mp (tendsto_rsmul_self_approx (B := B) y)
    (ε / (2 * (‖rsmul x e‖ + 1))) (div_pos hε (mul_pos (by norm_num) hxe_pos))
  let d : B := cfcₙ (fun t : ℝ => t / (t + ((kd + 1 : ℕ) : ℝ)⁻¹)) (innerR B y y)
  have h2 : ‖y - rsmul y d‖ < ε / (2 * (‖rsmul x e‖ + 1)) := by
    simpa [dist_eq_norm, norm_sub_rev, d] using hkd kd (le_refl kd)
  refine ⟨rankOne (B := B') (pushTmul ψ x (ψ e)) (pushTmul ψ y (ψ d)),
    Submodule.subset_span ⟨pushTmul ψ x (ψ e), pushTmul ψ y (ψ d), rfl⟩, ?_⟩
  rw [← pushforwardOp_rankOne_rsmul ψ x y e d, dist_eq_norm, ← pushforwardOp_sub]
  have ht1 : ‖x - rsmul x e‖ * ‖y‖ < ε / 2 :=
    calc ‖x - rsmul x e‖ * ‖y‖
        ≤ ‖x - rsmul x e‖ * (‖y‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (2 * (‖y‖ + 1))) * (‖y‖ + 1) :=
          mul_lt_mul_of_pos_right h1 hy_pos
      _ = ε / 2 := by field_simp [hy_pos.ne']
  have ht2 : ‖rsmul x e‖ * ‖y - rsmul y d‖ < ε / 2 :=
    calc ‖rsmul x e‖ * ‖y - rsmul y d‖
        ≤ (‖rsmul x e‖ + 1) * ‖y - rsmul y d‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖rsmul x e‖ + 1) * (ε / (2 * (‖rsmul x e‖ + 1))) :=
          mul_lt_mul_of_pos_left h2 hxe_pos
      _ = ε / 2 := by field_simp [hxe_pos.ne']
  calc ‖pushforwardOp ψ (rankOne (B := B) x y - rankOne (B := B) (rsmul x e) (rsmul y d))‖
      ≤ ‖rankOne (B := B) x y - rankOne (B := B) (rsmul x e) (rsmul y d)‖ :=
        norm_pushforwardOp_le ψ _
    _ = ‖rankOne (B := B) (x - rsmul x e) y + rankOne (B := B) (rsmul x e) (y - rsmul y d)‖ := by
        rw [pushforwardOp_rankOne_sub_approx]
    _ ≤ ‖rankOne (B := B) (x - rsmul x e) y‖ + ‖rankOne (B := B) (rsmul x e) (y - rsmul y d)‖ :=
        norm_add_le _ _
    _ ≤ ‖x - rsmul x e‖ * ‖y‖ + ‖rsmul x e‖ * ‖y - rsmul y d‖ :=
        add_le_add (norm_rankOne_le _ _) (norm_rankOne_le _ _)
    _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
    _ = ε := add_halves ε

/-- Pushforward preserves compact operators: `T ∈ 𝒦_B(E) → T ⊗_ψ 1 ∈ 𝒦_{B'}(E ⊗_ψ B')`
(for ANY non-unital `⋆`-homomorphism `ψ`, with no non-degeneracy hypothesis). -/
private lemma pushforwardOp_finiteRank_mem_closure (R : Adjointable B E E)
    (hR : R ∈ finiteRankSubmodule B E) :
    pushforwardOp ψ R ∈ (finiteRankSubmodule B' (Pushforward B B' E ψ)).topologicalClosure := by
  let S : Submodule ℂ (Adjointable B' (Pushforward B B' E ψ) (Pushforward B B' E ψ)) :=
    (finiteRankSubmodule B' (Pushforward B B' E ψ)).topologicalClosure
  refine Submodule.span_induction (p := fun R _ => pushforwardOp ψ R ∈ S) ?_ ?_ ?_ ?_ hR
  · rintro _ ⟨x, y, rfl⟩
    exact (mem_compact_iff (B := B') (E := Pushforward B B' E ψ)).mp
      (pushforwardOp_rankOne_mem_compact ψ x y)
  · rw [pushforwardOp_zero]; exact S.zero_mem
  · intro a b _ _ ha hb; rw [pushforwardOp_add]; exact S.add_mem ha hb
  · intro c a _ ha; rw [pushforwardOp_smul]; exact S.smul_mem c ha

lemma pushforwardOp_mem_compact {T : Adjointable B E E}
    (hT : T ∈ compactClosedStarIdeal B E) :
    pushforwardOp ψ T ∈ compactClosedStarIdeal B' (Pushforward B B' E ψ) := by
  have hcont : Continuous (pushforwardOp ψ :
      Adjointable B E E → Adjointable B' (Pushforward B B' E ψ) (Pushforward B B' E ψ)) :=
    AddMonoidHomClass.continuous_of_bound
      ({ toFun := pushforwardOp ψ
         map_zero' := pushforwardOp_zero ψ
         map_add' := pushforwardOp_add ψ } :
        Adjointable B E E →+ Adjointable B' (Pushforward B B' E ψ) (Pushforward B B' E ψ))
      1 (fun S => by rw [one_mul]; exact norm_pushforwardOp_le ψ S)
  refine (mem_compact_iff (B := B') (E := Pushforward B B' E ψ)).mpr ?_
  have hsub : (pushforwardOp ψ) '' (finiteRankSubmodule B E : Set (Adjointable B E E)) ⊆
      closure (finiteRankSubmodule B' (Pushforward B B' E ψ) : Set _) := by
    rintro _ ⟨R, hR, rfl⟩
    exact pushforwardOp_finiteRank_mem_closure ψ R hR
  exact closure_minimal hsub isClosed_closure
    (image_closure_subset_closure_image hcont ⟨T, (mem_compact_iff (B := B) (E := E)).mp hT, rfl⟩)

/-- Induced non-unital `⋆`-homomorphism `𝒦_B(E) →⋆ₙₐ[ℂ] 𝒦_{B'}(E ⊗_ψ B')`. -/
noncomputable def pushforwardCompactHom :
    CompactOps B E →⋆ₙₐ[ℂ] CompactOps B' (Pushforward B B' E ψ) where
  toFun T := ⟨pushforwardOp ψ T.1, pushforwardOp_mem_compact ψ T.2⟩
  map_smul' c T := Subtype.ext (pushforwardOp_smul ψ c T.1)
  map_zero' := Subtype.ext (pushforwardOp_zero ψ)
  map_add' S T := Subtype.ext (pushforwardOp_add ψ S.1 T.1)
  map_mul' S T := Subtype.ext (pushforwardOp_comp ψ S.1 T.1)
  map_star' T := Subtype.ext (pushforwardOp_adj ψ T.1)

/-- Induced non-unital `⋆`-homomorphism `ℒ_B(E) →⋆ₙₐ[ℂ] ℒ_{B'}(E ⊗_ψ B')`. -/
noncomputable def pushforwardAdjointableHom :
    Adjointable B E E →⋆ₐ[ℂ] Adjointable B' (Pushforward B B' E ψ) (Pushforward B B' E ψ) where
  toFun := pushforwardOp ψ
  map_one' := pushforwardOp_id ψ
  map_mul' := pushforwardOp_comp ψ
  map_zero' := pushforwardOp_zero ψ
  map_add' := pushforwardOp_add ψ
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      pushforwardOp_smul, show (1 : Adjointable B E E) = Adjointable.id B E from rfl,
      pushforwardOp_id]; rfl
  map_star' := pushforwardOp_adj ψ

/-! ### Universal property and functoriality unitaries -/

/-- Build an adjointable isometry with dense range into a unitary equivalence. -/
noncomputable def equivOfIsometryDenseRange {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul B'ᵐᵒᵖ G] [CStarModule B'ᵐᵒᵖ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul B'ᵐᵒᵖ H] [CStarModule B'ᵐᵒᵖ H] [CompleteSpace H]
    (f : G →ₗ[ℂ] H)
    (hinner : ∀ x y : G, innerR B' (f x) (f y) = innerR B' x y)
    (_hrsmul : ∀ (x : G) (b' : B'), f (rsmul x b') = rsmul (f x) b')
    (hdense : DenseRange f) : AdjointableEquiv B' G H := by
  have hnorm : ∀ x : G, ‖f x‖ = ‖x‖ := fun x => by
    calc ‖f x‖ = √‖innerR B' (f x) (f x)‖ := norm_eq_sqrt_norm_innerR_self (B := B') (f x)
      _ = √‖innerR B' x x‖ := by rw [hinner]
      _ = ‖x‖ := (norm_eq_sqrt_norm_innerR_self (B := B') x).symm
  have hisom : Isometry f := AddMonoidHomClass.isometry_of_norm f hnorm
  have hbij : Function.Bijective f := by
    refine ⟨hisom.injective, ?_⟩
    have hclosed : IsClosed (Set.range f) := hisom.isClosedEmbedding.isClosed_range
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_range]
  let e := LinearEquiv.ofBijective f hbij
  refine
    { toAdjointable :=
        { toFun := e
          adjointFun := e.symm
          inner_map_left := fun x y => by
            calc innerR B' (e x) y
                = innerR B' (f x) (f (e.symm y)) := by
                    change innerR B' (f x) y = innerR B' (f x) (e (e.symm y))
                    rw [e.apply_symm_apply]
              _ = innerR B' x (e.symm y) := hinner x (e.symm y) }
      adj_comp_self := Adjointable.ext fun x => e.symm_apply_apply x
      self_comp_adj := Adjointable.ext fun y => e.apply_symm_apply y }

/-- Universal lifting from `E ⊗_ℂ B'` into any complete normed `ℂ`-space `G`. -/
noncomputable def pushforwardLiftBounded {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : E →ₗ[ℂ] B' →ₗ[ℂ] G) (C : ℝ) (_hC : 0 ≤ C)
    (hbound : ∀ z : E ⊗[ℂ] B', ‖TensorProduct.lift L z‖ ≤ C * preNorm ψ z) :
    { f : Pushforward B B' E ψ →L[ℂ] G // ∀ x b', f (pushTmul ψ x b') = L x b' } := by
  let L0 : E ⊗[ℂ] B' →ₗ[ℂ] G := TensorProduct.lift L
  let Lq : PrePushforwardQuot ψ E →ₗ[ℂ] G :=
    (preNullSubmodule ψ E).liftQ L0 fun z hz => by
      change L0 z = 0
      have hle := hbound z
      have hz' : preInner ψ z z = 0 := hz; rw [preNorm, hz', norm_zero, Real.sqrt_zero, mul_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have huc : UniformContinuous (fun q : PrePushforwardQuot ψ E => Lq q) :=
    (LinearMap.mkContinuous Lq C fun q => by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact hbound z).uniformContinuous
  let ffun : Pushforward B B' E ψ → G := UniformSpace.Completion.extension Lq
  have hfcoe : ∀ q, ffun (pushCoe ψ q) = Lq q :=
    UniformSpace.Completion.extension_coe huc
  have hfcont : Continuous ffun := UniformSpace.Completion.continuous_extension
  let flin : Pushforward B B' E ψ →ₗ[ℂ] G :=
    { toFun := ffun
      map_add' := pushforward_induction₂ ψ
        (isClosed_eq (hfcont.comp (continuous_fst.add continuous_snd))
          ((hfcont.comp continuous_fst).add (hfcont.comp continuous_snd)))
        (fun q₁ q₂ => by rw [← pushCoe_add, hfcoe, hfcoe, hfcoe, map_add])
      map_smul' := fun c =>
        pushforward_induction (P := fun u : Pushforward B B' E ψ => ffun (c • u) = c • ffun u) ψ
          (isClosed_eq (hfcont.comp ((continuous_const (y := c)).smul continuous_id))
            ((continuous_const (y := c)).smul hfcont))
          (fun q => by rw [← pushCoe_smul, hfcoe, hfcoe, map_smul]) }
  refine ⟨LinearMap.mkContinuous flin C fun u =>
    pushforward_induction ψ
      (isClosed_le hfcont.norm (continuous_const.mul continuous_norm))
      (fun q => by
        change ‖ffun (pushCoe ψ q)‖ ≤ C * ‖pushCoe ψ q‖
        rw [hfcoe, norm_pushCoe]
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact hbound z) u,
    fun x b' => hfcoe _⟩

/-- Universal lifting of an inner-product-preserving map `L : E → B' → G` to an isometry
`Pushforward B B' E ψ →ₗ[ℂ] G`. -/
noncomputable def pushforwardLift {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul B'ᵐᵒᵖ G] [CStarModule B'ᵐᵒᵖ G] [CompleteSpace G]
    (L : E →ₗ[ℂ] B' →ₗ[ℂ] G)
    (hinner : ∀ (x₁ x₂ : E) (b₁ b₂ : B'),
      innerR B' (L x₁ b₁) (L x₂ b₂) = star b₁ * ψ (innerR B x₁ x₂) * b₂) :
    { f : Pushforward B B' E ψ →ₗ[ℂ] G //
      (∀ x b', f (pushTmul ψ x b') = L x b') ∧
      (∀ u v, innerR B' (f u) (f v) = innerR B' u v) ∧
      (∀ (u : Pushforward B B' E ψ) (b' : B'), f (rsmul u b') = rsmul (f u) b') } := by
  have hinner0 : ∀ z w : E ⊗[ℂ] B',
      innerR B' (TensorProduct.lift L z) (TensorProduct.lift L w) = preInner ψ z w := fun z w => by
    induction z using TensorProduct.inductionOn with
    | add a₁ a₂ ih₁ ih₂ => rw [map_add, innerR_add_left, ih₁, ih₂, preInner_add_left]
    | tmul x₁ b₁ =>
      induction w using TensorProduct.inductionOn with
      | add c₁ c₂ ih₁ ih₂ => rw [map_add, innerR_add_right, ih₁, ih₂, preInner_add_right]
      | tmul x₂ b₂ => simpa only [TensorProduct.lift.tmul, preInner_tmul] using hinner x₁ x₂ b₁ b₂
  obtain ⟨f, hf_tmul⟩ := pushforwardLiftBounded ψ L 1 zero_le_one fun z => by
    rw [one_mul, norm_eq_sqrt_norm_innerR_self (B := B'), hinner0]; rfl
  have hf_inner : ∀ u v, innerR B' (f u) (f v) = innerR B' u v :=
    pushforward_induction₂ ψ
      (isClosed_eq
        (continuous_innerR.comp ((f.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd)))
        (continuous_pushInner ψ))
      (fun q₁ q₂ => by
        obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        have hcoe : ∀ z : E ⊗[ℂ] B',
            f (pushCoe ψ (Submodule.Quotient.mk z)) = TensorProduct.lift L z := fun z => by
          induction z using TensorProduct.inductionOn with
          | tmul x b' => exact hf_tmul x b'
          | add a₁ a₂ ih₁ ih₂ => rw [Submodule.Quotient.mk_add, pushCoe_add, map_add, map_add, ih₁, ih₂]
        rw [hcoe, hcoe, innerR_pushforward, pushInner_coe]
        exact hinner0 z₁ z₂)
  have hf_rsmul : ∀ (u : Pushforward B B' E ψ) (b' : B'), f (rsmul u b') = rsmul (f u) b' := fun u b' => by
    have heq0 : innerR B' (f (rsmul u b') - rsmul (f u) b')
        (f (rsmul u b') - rsmul (f u) b') = 0 := by
      have hL : ∀ x y : Pushforward B B' E ψ, pushInner ψ (pushRsmul ψ b' x) y =
          star b' * pushInner ψ x y := fun x y => by
        calc pushInner ψ (pushRsmul ψ b' x) y
            = star (pushInner ψ y (pushRsmul ψ b' x)) := (pushInner_star ψ _ _).symm
          _ = star (pushInner ψ y x * b') := by rw [pushInner_rsmul_right]
          _ = star b' * star (pushInner ψ y x) := star_mul _ _
          _ = star b' * pushInner ψ x y := by rw [pushInner_star]
      rw [innerR_sub_left, innerR_sub_right, innerR_sub_right]
      simp only [innerR_rsmul_left, innerR_rsmul_right, hf_inner,
        innerR_pushforward, rsmul_pushforward, hL, pushInner_rsmul_right, mul_assoc]
      abel
    exact sub_eq_zero.mp ((innerR_self_eq_zero_iff _).mp heq0)
  exact ⟨f.toLinearMap, hf_tmul, hf_inner, hf_rsmul⟩

lemma pushforwardLift_tmul {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul B'ᵐᵒᵖ G] [CStarModule B'ᵐᵒᵖ G] [CompleteSpace G]
    (L : E →ₗ[ℂ] B' →ₗ[ℂ] G)
    (hinner : ∀ (x₁ x₂ : E) (b₁ b₂ : B'),
      innerR B' (L x₁ b₁) (L x₂ b₂) = star b₁ * ψ (innerR B x₁ x₂) * b₂)
    (x : E) (b' : B') :
    (pushforwardLift ψ L hinner).1 (pushTmul ψ x b') = L x b' :=
  (pushforwardLift ψ L hinner).2.1 x b'

noncomputable def pushforwardIdEquivAux :
    { U : AdjointableEquiv B (Pushforward B B E (NonUnitalStarAlgHom.id ℂ B)) E //
      ∀ (x : E) (b : B), U (pushTmul (NonUnitalStarAlgHom.id ℂ B) x b) = rsmul x b } := by
  let L : E →ₗ[ℂ] B →ₗ[ℂ] E :=
    { toFun := fun x =>
        { toFun := fun b => rsmul x b
          map_add' := fun _ _ => rsmul_add_right x _ _
          map_smul' := fun c b => rsmul_smul_right c x b }
      map_add' := fun x y => LinearMap.ext fun b => rsmul_add_left x y b
      map_smul' := fun c x => LinearMap.ext fun b => rsmul_smul_left c x b }
  obtain ⟨f, hf_tmul, hf_inner, hf_rsmul⟩ :=
    pushforwardLift (NonUnitalStarAlgHom.id ℂ B) L fun x₁ x₂ b₁ b₂ => by
      simp [L, innerR_rsmul_left, innerR_rsmul_right, mul_assoc]
  refine ⟨equivOfIsometryDenseRange f hf_inner hf_rsmul ?_, hf_tmul⟩
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (tendsto_rsmul_self_approx (B := B) x) ε hε
  let b : B := cfcₙ (fun t : ℝ => t / (t + ((k + 1 : ℕ) : ℝ)⁻¹)) (innerR B x x)
  refine ⟨f (pushTmul _ x b), ⟨_, rfl⟩, ?_⟩
  rw [hf_tmul]
  simpa [L, dist_comm, b] using hk k (le_refl k)

/-- Unitary equivalence `E ⊗_id B ≃_u E`. -/
noncomputable def pushforwardIdEquiv :
    AdjointableEquiv B (Pushforward B B E (NonUnitalStarAlgHom.id ℂ B)) E :=
  pushforwardIdEquivAux.1

@[simp]
lemma pushforwardIdEquiv_tmul (x : E) (b : B) :
    pushforwardIdEquiv (pushTmul (NonUnitalStarAlgHom.id ℂ B) x b) = rsmul x b :=
  pushforwardIdEquivAux.2 x b

noncomputable def pushforwardCompEquivAux {B'' : Type*}
    [NonUnitalCStarAlgebra B''] [PartialOrder B''] [StarOrderedRing B'']
    (φ : B' →⋆ₙₐ[ℂ] B'') :
    { U : AdjointableEquiv B''
        (Pushforward B' B'' (Pushforward B B' E ψ) φ)
        (Pushforward B B'' E (φ.comp ψ)) //
      ∀ (x : E) (b' : B') (b'' : B''),
        U (pushTmul φ (pushTmul ψ x b') b'') = pushTmul (φ.comp ψ) x (φ b' * b'') } := by
  let g0_lin (b'' : B'') : E →ₗ[ℂ] B' →ₗ[ℂ] Pushforward B B'' E (φ.comp ψ) :=
    { toFun := fun x =>
        { toFun := fun b' => pushTmul (φ.comp ψ) x (φ b' * b'')
          map_add' := fun _ _ => by simp [map_add, add_mul, pushTmul_add_right]
          map_smul' := fun c _ => by simp [map_smul, smul_mul_assoc, pushTmul_smul_right] }
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [pushTmul_add_left]
      map_smul' := fun c _ => LinearMap.ext fun _ => by simp [pushTmul_smul_left] }
  have hg0_inner : ∀ (b₁ b₂ : B'') (z₁ z₂ : E ⊗[ℂ] B'),
      innerR B'' (TensorProduct.lift (g0_lin b₁) z₁) (TensorProduct.lift (g0_lin b₂) z₂) =
        star b₁ * φ (preInner ψ z₁ z₂) * b₂ := fun b₁ b₂ z₁ z₂ => by
    induction z₁ using TensorProduct.inductionOn with
    | add a₁ a₂ ih₁ ih₂ =>
      rw [map_add, innerR_add_left, ih₁, ih₂, preInner_add_left, map_add, mul_add, add_mul]
    | tmul x₁ c₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | add a₁ a₂ ih₁ ih₂ =>
        rw [map_add, innerR_add_right, ih₁, ih₂, preInner_add_right, map_add, mul_add, add_mul]
      | tmul x₂ c₂ =>
        simp [g0_lin, innerR_pushforward, pushInner_tmul, preInner_tmul,
          NonUnitalStarAlgHom.comp_apply, star_mul, map_mul, map_star, mul_assoc]
  let g0 (b'' : B'') := pushforwardLiftBounded ψ (g0_lin b'') ‖b''‖ (norm_nonneg b'') fun z => by
    have hsq : ‖TensorProduct.lift (g0_lin b'') z‖ ^ 2 ≤ (‖b''‖ * preNorm ψ z) ^ 2 := by
      rw [norm_sq_eq_norm_innerR_self (B := B''), hg0_inner]
      calc ‖star b'' * φ (preInner ψ z z) * b''‖
          ≤ ‖star b''‖ * ‖φ (preInner ψ z z)‖ * ‖b''‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ‖b''‖ * ‖preInner ψ z z‖ * ‖b''‖ := by
            rw [norm_star]; gcongr
            exact NonUnitalStarAlgHom.norm_apply_le φ _
        _ = (‖b''‖ * preNorm ψ z) ^ 2 := by
            simp only [preNorm, mul_pow, Real.sq_sqrt (norm_nonneg _)]; ring
    nlinarith [norm_nonneg (TensorProduct.lift (g0_lin b'') z),
      mul_nonneg (norm_nonneg b'') (preNorm_nonneg ψ z)]
  have hg_inner : ∀ (u v : Pushforward B B' E ψ) (b₁ b₂ : B''),
      innerR B'' ((g0 b₁).1 u) ((g0 b₂).1 v) = star b₁ * φ (innerR B' u v) * b₂ := fun u v b₁ b₂ => by
    have hcl : IsClosed { p : Pushforward B B' E ψ × Pushforward B B' E ψ |
        innerR B'' ((g0 b₁).1 p.1) ((g0 b₂).1 p.2) = star b₁ * φ (innerR B' p.1 p.2) * b₂ } :=
      isClosed_eq
        (continuous_innerR.comp
          (((g0 b₁).1.continuous.comp continuous_fst).prodMk ((g0 b₂).1.continuous.comp continuous_snd)))
        (((continuous_const (y := star b₁)).mul ((AddMonoidHomClass.continuous_of_bound φ.toAddMonoidHom 1
          fun b => by rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le φ b).comp
          (continuous_pushInner ψ))).mul (continuous_const (y := b₂)))
    refine pushforward_induction₂ (P := fun u v : Pushforward B B' E ψ => innerR B'' ((g0 b₁).1 u) ((g0 b₂).1 v) = star b₁ * φ (innerR B' u v) * b₂) ψ hcl (fun q₁ q₂ => ?_) u v
    obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    have hcoe : ∀ (b : B'') (z : E ⊗[ℂ] B'),
        (g0 b).1 (pushCoe ψ (Submodule.Quotient.mk z)) = TensorProduct.lift (g0_lin b) z :=
      fun b z => by
        induction z using TensorProduct.inductionOn with
        | tmul x c => exact (g0 b).2 x c
        | add a₁ a₂ ih₁ ih₂ => rw [Submodule.Quotient.mk_add, pushCoe_add, map_add, map_add, ih₁, ih₂]
    change innerR B'' ((g0 b₁).1 (pushCoe ψ (Submodule.Quotient.mk z₁)))
      ((g0 b₂).1 (pushCoe ψ (Submodule.Quotient.mk z₂))) =
      star b₁ * φ (pushInner ψ (pushCoe ψ (Submodule.Quotient.mk z₁)) (pushCoe ψ (Submodule.Quotient.mk z₂))) * b₂
    rw [hcoe, hcoe, pushInner_coe]
    exact hg0_inner b₁ b₂ z₁ z₂
  let L : Pushforward B B' E ψ →ₗ[ℂ] B'' →ₗ[ℂ] Pushforward B B'' E (φ.comp ψ) :=
    { toFun := fun u =>
        { toFun := fun b'' => (g0 b'').1 u
          map_add' := fun b₁ b₂ => by
            refine pushforward_induction ψ
              (isClosed_eq (g0 (b₁ + b₂)).1.continuous
                ((g0 b₁).1.continuous.add (g0 b₂).1.continuous))
              (fun q => by
                obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
                induction z using TensorProduct.inductionOn with
                | add a₁ a₂ ih₁ ih₂ =>
                  change (g0 (b₁ + b₂)).1 (pushCoe ψ (Submodule.Quotient.mk (a₁ + a₂))) =
                    (g0 b₁).1 (pushCoe ψ (Submodule.Quotient.mk (a₁ + a₂))) +
                    (g0 b₂).1 (pushCoe ψ (Submodule.Quotient.mk (a₁ + a₂)))
                  rw [Submodule.Quotient.mk_add, pushCoe_add, map_add, map_add, map_add,
                    show (g0 (b₁ + b₂)).1 (pushCoe ψ (Submodule.Quotient.mk a₁)) =
                      (g0 b₁).1 (pushCoe ψ (Submodule.Quotient.mk a₁)) +
                      (g0 b₂).1 (pushCoe ψ (Submodule.Quotient.mk a₁)) from ih₁,
                    show (g0 (b₁ + b₂)).1 (pushCoe ψ (Submodule.Quotient.mk a₂)) =
                      (g0 b₁).1 (pushCoe ψ (Submodule.Quotient.mk a₂)) +
                      (g0 b₂).1 (pushCoe ψ (Submodule.Quotient.mk a₂)) from ih₂]; abel
                | tmul x c =>
                  change (g0 (b₁ + b₂)).1 (pushTmul ψ x c) =
                    (g0 b₁).1 (pushTmul ψ x c) + (g0 b₂).1 (pushTmul ψ x c)
                  rw [(g0 (b₁ + b₂)).2, (g0 b₁).2, (g0 b₂).2]
                  simp [g0_lin, mul_add, pushTmul_add_right]) u
          map_smul' := fun r b => by
            refine pushforward_induction (P := fun v : Pushforward B B' E ψ =>
                (g0 (r • b)).1 v = r • (g0 b).1 v) ψ
              (isClosed_eq (g0 (r • b)).1.continuous
                ((continuous_const (y := r)).smul (g0 b).1.continuous))
              (fun q => by
                obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
                induction z using TensorProduct.inductionOn with
                | add a₁ a₂ ih₁ ih₂ =>
                  rw [Submodule.Quotient.mk_add, pushCoe_add, map_add, map_add, ih₁, ih₂, smul_add]
                | tmul x c =>
                  change (g0 (r • b)).1 (pushTmul ψ x c) = r • (g0 b).1 (pushTmul ψ x c)
                  rw [(g0 (r • b)).2, (g0 b).2]
                  simp [g0_lin, mul_smul_comm, pushTmul_smul_right]) u }
      map_add' := fun u₁ u₂ => LinearMap.ext fun b'' => (g0 b'').1.map_add u₁ u₂
      map_smul' := fun r u => LinearMap.ext fun b'' => (g0 b'').1.map_smul r u }
  obtain ⟨f, hf_tmul, hf_inner, hf_rsmul⟩ :=
    pushforwardLift φ L fun u v b₁ b₂ => hg_inner u v b₁ b₂
  have htmul_mem : ∀ (x : E) (b'' : B''),
      pushTmul (φ.comp ψ) x b'' ∈ closure (Set.range f) := fun x b'' => by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp (tendsto_rsmul_self_approx (B := B) x)
      (ε / (2 * (‖b''‖ + 1))) (by positivity)
    let e₁ : B := cfcₙ (fun t : ℝ => t / (t + ((k₁ + 1 : ℕ) : ℝ)⁻¹)) (innerR B x x)
    have he₁ : ‖x - rsmul x e₁‖ < ε / (2 * (‖b''‖ + 1)) := by
      simpa [dist_eq_norm, norm_sub_rev, e₁] using hk₁ k₁ (le_refl k₁)
    obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp (tendsto_rsmul_self_approx (B := B) (rsmul x e₁))
      (ε / (2 * (‖b''‖ + 1))) (by positivity)
    let e₂ : B := cfcₙ (fun t : ℝ => t / (t + ((k₂ + 1 : ℕ) : ℝ)⁻¹)) (innerR B (rsmul x e₁) (rsmul x e₁))
    have he₂ : ‖rsmul x e₁ - rsmul (rsmul x e₁) e₂‖ < ε / (2 * (‖b''‖ + 1)) := by
      simpa [dist_eq_norm, norm_sub_rev, e₂] using hk₂ k₂ (le_refl k₂)
    refine ⟨f (pushTmul φ (pushTmul ψ x (ψ e₁)) (φ (ψ e₂) * b'')), ⟨_, rfl⟩, ?_⟩
    have hf_eq : f (pushTmul φ (pushTmul ψ x (ψ e₁)) (φ (ψ e₂) * b'')) =
        pushTmul (φ.comp ψ) (rsmul (rsmul x e₁) e₂) b'' := by
      rw [hf_tmul]
      change (g0 (φ (ψ e₂) * b'')).1 (pushTmul ψ x (ψ e₁)) = _
      rw [(g0 _).2]
      dsimp only [g0_lin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [rsmul_mul, pushTmul_rsmul_eq, NonUnitalStarAlgHom.comp_apply, map_mul, map_mul]
      simp only [mul_assoc]
    rw [hf_eq, dist_eq_norm]
    have hsub : pushTmul (φ.comp ψ) x b'' - pushTmul (φ.comp ψ) (rsmul (rsmul x e₁) e₂) b'' =
        pushTmul (φ.comp ψ) (x - rsmul (rsmul x e₁) e₂) b'' := by
      symm
      rw [sub_eq_add_neg, show -rsmul (rsmul x e₁) e₂ = (-1 : ℂ) • rsmul (rsmul x e₁) e₂ by simp,
        pushTmul_add_left, pushTmul_smul_left]
      simp [sub_eq_add_neg]
    rw [hsub]
    calc ‖pushTmul (φ.comp ψ) (x - rsmul (rsmul x e₁) e₂) b''‖
        ≤ ‖x - rsmul (rsmul x e₁) e₂‖ * ‖b''‖ := norm_pushTmul_le _ _ _
      _ ≤ (‖x - rsmul x e₁‖ + ‖rsmul x e₁ - rsmul (rsmul x e₁) e₂‖) * ‖b''‖ := by
          gcongr; simpa only [sub_add_sub_cancel] using norm_add_le (x - rsmul x e₁) (rsmul x e₁ - rsmul (rsmul x e₁) e₂)
      _ < (ε / (2 * (‖b''‖ + 1)) + ε / (2 * (‖b''‖ + 1))) * (‖b''‖ + 1) := by
          nlinarith [norm_nonneg b'', norm_nonneg (x - rsmul x e₁), norm_nonneg (rsmul x e₁ - rsmul (rsmul x e₁) e₂)]
      _ = ε := by field_simp; ring
  have hcl_sub : (Submodule.span ℂ { z : Pushforward B B'' E (φ.comp ψ) |
      ∃ (x : E) (b'' : B''), z = pushTmul (φ.comp ψ) x b'' } : Set _) ⊆ closure (Set.range f) := by
    let S : Submodule ℂ (Pushforward B B'' E (φ.comp ψ)) := f.range.topologicalClosure
    have hS : (S : Set _) = closure (Set.range f) := rfl
    rw [← hS]
    intro z hz
    exact Submodule.span_induction (p := fun z _ => z ∈ S)
      (by rintro _ ⟨x, b'', rfl⟩; exact htmul_mem x b'')
      S.zero_mem (fun a b _ _ ha hb => S.add_mem ha hb) (fun r a _ ha => S.smul_mem r ha) hz
  have hdense_final : ∀ z : Pushforward B B'' E (φ.comp ψ), z ∈ closure (Set.range f) := fun z => by
    have := closure_mono hcl_sub (dense_span_pushTmul (φ.comp ψ) z)
    rwa [closure_closure] at this
  exact ⟨equivOfIsometryDenseRange f hf_inner hf_rsmul hdense_final, fun x b' b'' => by
    change f (pushTmul φ (pushTmul ψ x b') b'') = pushTmul (φ.comp ψ) x (φ b' * b'')
    rw [hf_tmul]; change (g0 b'').1 (pushTmul ψ x b') = _; exact (g0 b'').2 x b'⟩

/-- Unitary equivalence `(E ⊗_ψ B') ⊗_φ B'' ≃_u E ⊗_{φ ∘ ψ} B''`. -/
noncomputable def pushforwardCompEquiv {B'' : Type*}
    [NonUnitalCStarAlgebra B''] [PartialOrder B''] [StarOrderedRing B'']
    (φ : B' →⋆ₙₐ[ℂ] B'') :
    AdjointableEquiv B''
      (Pushforward B' B'' (Pushforward B B' E ψ) φ)
      (Pushforward B B'' E (φ.comp ψ)) :=
  (pushforwardCompEquivAux (ψ := ψ) (E := E) φ).1

@[simp]
lemma pushforwardCompEquiv_tmul {B'' : Type*}
    [NonUnitalCStarAlgebra B''] [PartialOrder B''] [StarOrderedRing B'']
    (φ : B' →⋆ₙₐ[ℂ] B'') (x : E) (b' : B') (b'' : B'') :
    pushforwardCompEquiv (ψ := ψ) (E := E) φ (pushTmul φ (pushTmul ψ x b') b'') =
      pushTmul (φ.comp ψ) x (φ b' * b'') :=
  (pushforwardCompEquivAux (ψ := ψ) (E := E) φ).2 x b' b''

noncomputable def pushforwardDirectSumEquivAux {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂] [CompleteSpace E₂] :
    { U : AdjointableEquiv B'
        (Pushforward B B' (DirectSumMod B E₁ E₂) ψ)
        (DirectSumMod B' (Pushforward B B' E₁ ψ) (Pushforward B B' E₂ ψ)) //
      ∀ (p : DirectSumMod B E₁ E₂) (b' : B'),
        U (pushTmul ψ p b') = (WithCStarModule.equiv B'ᵐᵒᵖ _).symm (pushTmul ψ p.1 b', pushTmul ψ p.2 b') } := by
  let L : DirectSumMod B E₁ E₂ →ₗ[ℂ] B' →ₗ[ℂ]
      DirectSumMod B' (Pushforward B B' E₁ ψ) (Pushforward B B' E₂ ψ) :=
    { toFun := fun p =>
        { toFun := fun b' => (pushTmul ψ p.1 b', pushTmul ψ p.2 b')
          map_add' := fun _ _ => Prod.ext (pushTmul_add_right ψ _ _ _) (pushTmul_add_right ψ _ _ _)
          map_smul' := fun c _ => Prod.ext (pushTmul_smul_right ψ c _ _) (pushTmul_smul_right ψ c _ _) }
      map_add' := fun _ _ => LinearMap.ext fun _ =>
        Prod.ext (pushTmul_add_left ψ _ _ _) (pushTmul_add_left ψ _ _ _)
      map_smul' := fun c _ => LinearMap.ext fun _ =>
        Prod.ext (pushTmul_smul_left ψ c _ _) (pushTmul_smul_left ψ c _ _) }
  obtain ⟨f, hf_tmul, hf_inner, hf_rsmul⟩ :=
    pushforwardLift ψ L fun p₁ p₂ b₁ b₂ => by
      change pushInner ψ (pushTmul ψ p₁.1 b₁) (pushTmul ψ p₂.1 b₂) +
          pushInner ψ (pushTmul ψ p₁.2 b₁) (pushTmul ψ p₂.2 b₂) =
        star b₁ * ψ (innerR B p₁.1 p₂.1 + innerR B p₁.2 p₂.2) * b₂
      rw [pushInner_tmul, pushInner_tmul, map_add, mul_add, add_mul]
  refine ⟨equivOfIsometryDenseRange f hf_inner hf_rsmul ?_, fun p b' => hf_tmul p b'⟩
  intro u
  let u₁ : Pushforward B B' E₁ ψ := u.1
  let u₂ : Pushforward B B' E₂ ψ := u.2
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨v₁, hv₁, hd₁⟩ := Metric.mem_closure_iff.mp (dense_span_pushTmul ψ u₁) (ε / 2) (by linarith)
  obtain ⟨v₂, hv₂, hd₂⟩ := Metric.mem_closure_iff.mp (dense_span_pushTmul ψ u₂) (ε / 2) (by linarith)
  let mkD : Pushforward B B' E₁ ψ → Pushforward B B' E₂ ψ →
      DirectSumMod B' (Pushforward B B' E₁ ψ) (Pushforward B B' E₂ ψ) :=
    fun a b => (WithCStarModule.equiv B'ᵐᵒᵖ _).symm (a, b)
  let mkB : E₁ → E₂ → DirectSumMod B E₁ E₂ :=
    fun a b => (WithCStarModule.equiv Bᵐᵒᵖ _).symm (a, b)
  have h1 : mkD v₁ 0 ∈ f.range := by
    refine Submodule.span_induction (p := fun v _ => mkD v 0 ∈ f.range)
      ?_ ?_ ?_ ?_ hv₁
    · rintro _ ⟨x, b', rfl⟩
      exact ⟨pushTmul ψ (mkB x 0) b', by
        rw [hf_tmul]; exact Prod.ext rfl (pushTmul_zero_left ψ b')⟩
    · exact ⟨0, by rw [map_zero]; rfl⟩
    · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [map_add, ha, hb]; exact Prod.ext rfl (add_zero 0)⟩
    · rintro c _ _ ⟨a, ha⟩
      exact ⟨c • a, by rw [map_smul, ha]; exact Prod.ext rfl (smul_zero c)⟩
  have h2 : mkD 0 v₂ ∈ f.range := by
    refine Submodule.span_induction (p := fun v _ => mkD 0 v ∈ f.range)
      ?_ ?_ ?_ ?_ hv₂
    · rintro _ ⟨x, b', rfl⟩
      exact ⟨pushTmul ψ (mkB 0 x) b', by
        rw [hf_tmul]; exact Prod.ext (pushTmul_zero_left ψ b') rfl⟩
    · exact ⟨0, by rw [map_zero]; rfl⟩
    · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [map_add, ha, hb]; exact Prod.ext (add_zero 0) rfl⟩
    · rintro c _ _ ⟨a, ha⟩
      exact ⟨c • a, by rw [map_smul, ha]; exact Prod.ext (smul_zero c) rfl⟩
  obtain ⟨w, hw⟩ := f.range.add_mem h1 h2
  refine ⟨f w, ⟨w, rfl⟩, ?_⟩
  rw [hw, show mkD v₁ 0 + mkD 0 v₂ = mkD v₁ v₂ from Prod.ext (add_zero _) (zero_add _)]
  rw [dist_eq_norm] at hd₁ hd₂ ⊢
  calc ‖u - mkD v₁ v₂‖
      ≤ ‖u₁ - v₁‖ + ‖u₂ - v₂‖ := by
        have hsub : u - mkD v₁ v₂ = mkD (u₁ - v₁) (u₂ - v₂) := rfl
        rw [hsub]
        have hsq : ‖mkD (u₁ - v₁) (u₂ - v₂)‖ ^ 2 ≤ (‖u₁ - v₁‖ + ‖u₂ - v₂‖) ^ 2 := by
          rw [norm_sq_eq_norm_innerR_self (B := B')]
          have : ‖innerR B' (u₁ - v₁) (u₁ - v₁) + innerR B' (u₂ - v₂) (u₂ - v₂)‖ ≤
              ‖u₁ - v₁‖ ^ 2 + ‖u₂ - v₂‖ ^ 2 :=
            (norm_add_le _ _).trans_eq (by
              rw [← norm_sq_eq_norm_innerR_self (B := B'), ← norm_sq_eq_norm_innerR_self (B := B')])
          change ‖innerR B' (u₁ - v₁) (u₁ - v₁) + innerR B' (u₂ - v₂) (u₂ - v₂)‖ ≤ _
          nlinarith [norm_nonneg (u₁ - v₁), norm_nonneg (u₂ - v₂)]
        nlinarith [norm_nonneg (mkD (u₁ - v₁) (u₂ - v₂)),
          norm_nonneg (u₁ - v₁), norm_nonneg (u₂ - v₂)]
    _ < ε / 2 + ε / 2 := add_lt_add hd₁ hd₂
    _ = ε := add_halves ε

/-- Unitary equivalence `(E₁ ⊕ E₂) ⊗_ψ B' ≃_u (E₁ ⊗_ψ B') ⊕ (E₂ ⊗_ψ B')`. -/
noncomputable def pushforwardDirectSumEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂] [CompleteSpace E₂] :
    AdjointableEquiv B'
      (Pushforward B B' (DirectSumMod B E₁ E₂) ψ)
      (DirectSumMod B' (Pushforward B B' E₁ ψ) (Pushforward B B' E₂ ψ)) :=
  (pushforwardDirectSumEquivAux (ψ := ψ) (E₁ := E₁) (E₂ := E₂)).1

@[simp]
lemma pushforwardDirectSumEquiv_tmul {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Bᵐᵒᵖ E₁] [CStarModule Bᵐᵒᵖ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂] [CompleteSpace E₂]
    (p : DirectSumMod B E₁ E₂) (b' : B') :
    pushforwardDirectSumEquiv (ψ := ψ) (E₁ := E₁) (E₂ := E₂) (pushTmul ψ p b') =
      (WithCStarModule.equiv B'ᵐᵒᵖ _).symm (pushTmul ψ p.1 b', pushTmul ψ p.2 b') :=
  (pushforwardDirectSumEquivAux (ψ := ψ) (E₁ := E₁) (E₂ := E₂)).2 p b'

/-- Pushforward preserves unitary equivalence of Hilbert C*-modules. -/
noncomputable def pushforwardOfEquiv [CompleteSpace F] (U : AdjointableEquiv B E F) :
    AdjointableEquiv B' (Pushforward B B' E ψ) (Pushforward B B' F ψ) where
  toAdjointable := pushforwardOp ψ U.toAdjointable
  adj_comp_self := by
    change (pushforwardOp ψ U.toAdjointable).adj.comp (pushforwardOp ψ U.toAdjointable) = _
    rw [← pushforwardOp_adj, ← pushforwardOp_comp, show U.toAdjointable.adj.comp U.toAdjointable =
      Adjointable.id B E from U.adj_comp_self, pushforwardOp_id]
  self_comp_adj := by
    change (pushforwardOp ψ U.toAdjointable).comp (pushforwardOp ψ U.toAdjointable).adj = _
    rw [← pushforwardOp_adj, ← pushforwardOp_comp, show U.toAdjointable.comp U.toAdjointable.adj =
      Adjointable.id B F from U.self_comp_adj, pushforwardOp_id]

/-- Unitary equivalence `E ⊗_{ψ₁} B' ≃_u E ⊗_{ψ₂} B'` when `ψ₁ = ψ₂`. -/
noncomputable def pushforwardCongr {ψ₁ ψ₂ : B →⋆ₙₐ[ℂ] B'} (h : ψ₁ = ψ₂) :
    AdjointableEquiv B' (Pushforward B B' E ψ₁) (Pushforward B B' E ψ₂) := by
  subst h; exact AdjointableEquiv.refl B' _

lemma pushforwardSubsingleton_of_eq_zero (hψ : ψ = 0) :
    Subsingleton (Pushforward B B' E ψ) := by
  subst hψ
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ z : Pushforward B B' E (0 : B →⋆ₙₐ[ℂ] B'), z = 0 :=
    pushforward_induction (0 : B →⋆ₙₐ[ℂ] B')
      (isClosed_eq continuous_id continuous_const) fun q => by
        obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        induction t using TensorProduct.inductionOn with
        | add a b ih₁ ih₂ => rw [Submodule.Quotient.mk_add, pushCoe_add, ih₁, ih₂, add_zero]
        | tmul u b' =>
          exact norm_eq_zero.mp (by
            rw [show pushCoe (0 : B →⋆ₙₐ[ℂ] B') (Submodule.Quotient.mk (u ⊗ₜ[ℂ] b')) =
              pushTmul 0 u b' from rfl, norm_eq_sqrt_norm_pushInner_self, pushInner_tmul]; simp)
  rw [hzero x, hzero y]

lemma pushforwardSubsingleton_of_subsingleton [Subsingleton E] :
    Subsingleton (Pushforward B B' E ψ) := by
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ z : Pushforward B B' E ψ, z = 0 :=
    pushforward_induction ψ (isClosed_eq continuous_id continuous_const) fun q => by
      obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      induction t using TensorProduct.inductionOn with
      | add a b ih₁ ih₂ => rw [Submodule.Quotient.mk_add, pushCoe_add, ih₁, ih₂, add_zero]
      | tmul u b' =>
        rw [Subsingleton.elim u 0]
        exact pushTmul_zero_left ψ b'
  rw [hzero x, hzero y]

end PushforwardInst

end Pushforward

/-! ### Path modules, half-open path modules, and evaluation homomorphisms -/

section PathModules

/-- Evaluation `⋆`-homomorphism `evalHom t : C(unitInterval, B) →⋆ₙₐ[ℂ] B`. -/
def evalHom (B : Type*) [NonUnitalCStarAlgebra B] (t : unitInterval) :
    C(unitInterval, B) →⋆ₙₐ[ℂ] B where
  toFun f := f t
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- Constant path `⋆`-homomorphism `constHom B : B →⋆ₙₐ[ℂ] C(unitInterval, B)`. -/
def constHom (B : Type*) [NonUnitalCStarAlgebra B] :
    B →⋆ₙₐ[ℂ] C(unitInterval, B) where
  toFun b := ContinuousMap.const unitInterval b
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp]
lemma evalHom_apply {B : Type*} [NonUnitalCStarAlgebra B] (t : unitInterval)
    (f : C(unitInterval, B)) : evalHom B t f = f t := rfl

@[simp]
lemma constHom_apply {B : Type*} [NonUnitalCStarAlgebra B] (b : B) (t : unitInterval) :
    constHom B b t = b := rfl

@[simp]
lemma evalHom_comp_constHom (B : Type*) [NonUnitalCStarAlgebra B] (t : unitInterval) :
    (evalHom B t).comp (constHom B) = NonUnitalStarAlgHom.id ℂ B := by
  ext b; rfl

/-- Pointwise partial order on `C(α, B)` for compact `α`. -/
lemma continuousMap_nonneg_iff {α B : Type*} [TopologicalSpace α] [CompactSpace α]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {f : C(α, B)} : 0 ≤ f ↔ ∀ t : α, 0 ≤ f t := Iff.rfl

/-- Partition-of-unity approximation lemma for `C(unitInterval, E)`. -/
lemma exists_fin_partition_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : C(unitInterval, E)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (t : Fin k → unitInterval) (χ : Fin k → C(unitInterval, ℝ)),
      (∀ i s, 0 ≤ χ i s) ∧
      (∀ s, ∑ i : Fin k, χ i s = 1) ∧
      (∀ s, ‖f s - ∑ i : Fin k, (χ i s) • f (t i)‖ < ε) := by
  classical
  have hcover : ∀ x : unitInterval, ∃ U : Set unitInterval,
      IsOpen U ∧ x ∈ U ∧ ∀ s ∈ U, ‖f s - f x‖ < ε := fun x => by
    refine ⟨f ⁻¹' Metric.ball (f x) ε,
      Metric.isOpen_ball.preimage f.continuous,
      Metric.mem_ball_self hε,
      fun s hs => by simpa [dist_eq_norm] using hs⟩
  choose U hU_open hU_mem hU_bd using hcover
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hU_mem x⟩)
  let e := S.equivFin
  let k := S.card
  let t : Fin k → unitInterval := fun i => (e.symm i).1
  let V : Fin k → Set unitInterval := fun i => U (t i)
  have hV_open : ∀ i, IsOpen (V i) := fun i => hU_open (t i)
  have hV_cov : (Set.univ : Set unitInterval) ⊆ ⋃ i : Fin k, V i := fun x hx => by
    obtain ⟨y, hyS, hyU⟩ := Set.mem_iUnion₂.mp (hS hx)
    refine Set.mem_iUnion.mpr ⟨e ⟨y, hyS⟩, ?_⟩
    simpa [V, t] using hyU
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hV_open hV_cov
  let χ : Fin k → C(unitInterval, ℝ) := fun i =>
    ⟨fun s => ρ i s, (ρ i).continuous⟩
  have hχ_sum : ∀ s, ∑ i : Fin k, χ i s = 1 := fun s => by
    change ∑ i : Fin k, ρ i s = 1
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (Set.mem_univ s)
  refine ⟨k, t, χ, fun i s => ρ.nonneg i s, hχ_sum, fun s => ?_⟩
  have hsum_f : f s = ∑ i : Fin k, (χ i s) • f s := by
    rw [← Finset.sum_smul, hχ_sum s, one_smul]
  rw [hsum_f, ← Finset.sum_sub_distrib]
  have hstrict : ‖∑ i : Fin k, ((χ i s) • f s - (χ i s) • f (t i))‖ < ∑ i : Fin k, (χ i s) * ε := by
    calc ‖∑ i : Fin k, ((χ i s) • f s - (χ i s) • f (t i))‖
        ≤ ∑ i : Fin k, ‖(χ i s) • f s - (χ i s) • f (t i)‖ := norm_sum_le _ _
      _ < ∑ i : Fin k, (χ i s) * ε := by
          have hpos_ex : ∃ i₀ : Fin k, 0 < χ i₀ s := by
            by_contra hall
            push Not at hall
            have h0 : ∑ i : Fin k, χ i s = 0 :=
              Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (ρ.nonneg i s)
            linarith [hχ_sum s]
          obtain ⟨i₀, hi₀⟩ := hpos_ex
          refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
          · rw [← smul_sub, norm_smul, show ‖χ i s‖ = χ i s from Real.norm_of_nonneg (ρ.nonneg i s)]
            by_cases h0 : ρ i s = 0
            · simp [χ, h0]
            · exact mul_le_mul_of_nonneg_left
                (hU_bd (t i) s (hρ_sub i (subset_closure (Function.mem_support.mpr h0)))).le
                (ρ.nonneg i s)
          · rw [← smul_sub, norm_smul, show ‖χ i₀ s‖ = χ i₀ s from Real.norm_of_nonneg (ρ.nonneg i₀ s)]
            exact mul_lt_mul_of_pos_left
              (hU_bd (t i₀) s (hρ_sub i₀ (subset_closure (Function.mem_support.mpr hi₀.ne'))))
              hi₀
  rwa [← Finset.sum_mul, hχ_sum s, one_mul] at hstrict

/-- Pointwise `StarOrderedRing` structure on `C(α, B)` for compact `α` and a non-unital
C*-algebra `B`, constructed via continuity of the non-unital functional calculus square root. -/
noncomputable instance instStarOrderedRingContinuousMap {α B : Type*}
    [TopologicalSpace α] [CompactSpace α]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    StarOrderedRing C(α, B) := by
  refine StarOrderedRing.of_le_iff fun f g => ?_
  constructor
  · intro hfg
    let d : C(α, B) := g - f
    have hd_nn : ∀ t, 0 ≤ d t := fun t => sub_nonneg.mpr (hfg t)
    have hcont : ContinuousOn (cfcₙ Real.sqrt · : B → B)
        {a : B | IsSelfAdjoint a ∧ quasispectrum ℝ a ⊆ Set.Icc (0 : ℝ) ‖d‖} :=
      continuousOn_cfcₙ B isCompact_Icc Real.sqrt Real.continuous_sqrt.continuousOn Real.sqrt_zero
    have hs_cont : Continuous (fun t => cfcₙ Real.sqrt (d t)) :=
      hcont.comp_continuous d.continuous fun t => by
        refine ⟨IsSelfAdjoint.of_nonneg (hd_nn t), fun r hr => ?_⟩
        refine ⟨quasispectrum_nonneg_of_nonneg (d t) (hd_nn t) r hr, ?_⟩
        exact (Real.le_norm_self r).trans
          ((quasispectrum.norm_le_norm_of_mem hr).trans (ContinuousMap.norm_coe_le_norm d t))
    refine ⟨⟨fun t => cfcₙ Real.sqrt (d t), hs_cont⟩, ContinuousMap.ext fun t => ?_⟩
    change g t = f t + star (cfcₙ Real.sqrt (d t)) * cfcₙ Real.sqrt (d t)
    have hsa : IsSelfAdjoint (d t) := IsSelfAdjoint.of_nonneg (hd_nn t)
    have hspec_nn : ∀ r ∈ quasispectrum ℝ (d t), 0 ≤ r :=
      fun r hr => quasispectrum_nonneg_of_nonneg (d t) (hd_nn t) r hr
    have hstar : star (cfcₙ Real.sqrt (d t)) = cfcₙ Real.sqrt (d t) := by
      rw [← cfcₙ_star Real.sqrt (d t)]; rfl
    have hmul : cfcₙ Real.sqrt (d t) * cfcₙ Real.sqrt (d t) = d t := by
      rw [← cfcₙ_mul Real.sqrt Real.sqrt (d t)
        (Real.continuous_sqrt.continuousOn) (Real.sqrt_zero)
        (Real.continuous_sqrt.continuousOn) (Real.sqrt_zero)]
      calc cfcₙ (fun r => Real.sqrt r * Real.sqrt r) (d t)
          = cfcₙ (id : ℝ → ℝ) (d t) := cfcₙ_congr fun r hr => Real.mul_self_sqrt (hspec_nn r hr)
        _ = d t := cfcₙ_id ℝ (d t)
    rw [hstar, hmul]; exact (add_sub_cancel (f t) (g t)).symm
  · rintro ⟨p, rfl⟩ t
    exact le_add_of_nonneg_right (star_mul_self_nonneg (p t))

/-- `C(unitInterval, B)` is σ-unital whenever `B` is σ-unital. -/
instance isSigmaUnital_continuousMap {B : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [IsSigmaUnital B] :
    IsSigmaUnital C(unitInterval, B) where
  out := by
    obtain ⟨h, hh⟩ := IsSigmaUnital.out (B := B)
    refine ⟨fun n => constHom B (h n), ?_⟩
    let S := Submodule.span ℂ
      { y : C(unitInterval, B) | ∃ (n : ℕ) (g : C(unitInterval, B)), y = constHom B (h n) * g }
    intro f
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, t, χ, hχ_nn, hχ_sum, hf_bd⟩ := exists_fin_partition_approx f (ε / 2) (by linarith)
    have happrox : ∀ i : Fin k, ∃ u ∈ Submodule.span ℂ
        { y : B | ∃ (n : ℕ) (b : B), y = h n * b }, ‖f (t i) - u‖ < ε / (2 * (k + 1)) :=
      fun i => by
        obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp (hh (f (t i)))
          (ε / (2 * (k + 1))) (by positivity)
        exact ⟨u, hu, by simpa [dist_eq_norm] using hd⟩
    choose u hu hdu using happrox
    have hterm_mem : ∀ i : Fin k, (⟨fun s => (χ i s) • u i, (χ i).continuous.smul continuous_const⟩ :
        C(unitInterval, B)) ∈ S := fun i => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (hu i)
      · rintro _ ⟨n, b, rfl⟩
        refine Submodule.subset_span ⟨n, ⟨fun s => (χ i s) • b, (χ i).continuous.smul continuous_const⟩, ?_⟩
        ext s
        change (χ i s) • (h n * b) = h n * ((χ i s) • b)
        exact (mul_smul_comm (χ i s) (h n) b).symm
      · have h0 : (⟨fun s => (χ i s) • (0 : B), (χ i).continuous.smul continuous_const⟩ :
            C(unitInterval, B)) = 0 := ContinuousMap.ext fun s => by simp
        exact h0 ▸ S.zero_mem
      · intro a₁ a₂ _ _ ha₁ ha₂
        have hadd : (⟨fun s => (χ i s) • (a₁ + a₂), (χ i).continuous.smul continuous_const⟩ :
            C(unitInterval, B)) =
            ⟨fun s => (χ i s) • a₁, (χ i).continuous.smul continuous_const⟩ +
            ⟨fun s => (χ i s) • a₂, (χ i).continuous.smul continuous_const⟩ :=
          ContinuousMap.ext fun s => by simp [smul_add]
        exact hadd ▸ S.add_mem ha₁ ha₂
      · intro c a _ ha
        have hsmul : (⟨fun s => (χ i s) • (c • a), (χ i).continuous.smul continuous_const⟩ :
            C(unitInterval, B)) =
            c • ⟨fun s => (χ i s) • a, (χ i).continuous.smul continuous_const⟩ :=
          ContinuousMap.ext fun s => smul_comm _ _ _
        exact hsmul ▸ S.smul_mem c ha
    let w : C(unitInterval, B) := ∑ i : Fin k,
      ⟨fun s => (χ i s) • u i, (χ i).continuous.smul continuous_const⟩
    refine ⟨w, S.sum_mem fun i _ => hterm_mem i, ?_⟩
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_lt_iff _ hε).mpr fun s => ?_
    have hw : w s = ∑ i : Fin k, (χ i s) • u i := by
      have hsum_cm : ∀ (I : Finset (Fin k)) (g : Fin k → C(unitInterval, B)),
          (∑ i ∈ I, g i) s = ∑ i ∈ I, g i s := fun I g => by
        classical
        induction I using Finset.induction_on with
        | empty => rfl
        | insert a I ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousMap.add_apply, ih]
      exact hsum_cm Finset.univ _
    rw [ContinuousMap.sub_apply, hw]
    have hk_pos : (0 : ℝ) < k := by
      by_contra hk0
      have hk_eq : k = 0 := by exact_mod_cast (le_antisymm (not_lt.mp hk0) (Nat.cast_nonneg k))
      subst hk_eq
      have := hχ_sum 0
      simp at this
    calc ‖f s - ∑ i : Fin k, (χ i s) • u i‖
        ≤ ‖f s - ∑ i : Fin k, (χ i s) • f (t i)‖ +
            ‖∑ i : Fin k, ((χ i s) • f (t i) - (χ i s) • u i)‖ := by
          have : f s - ∑ i : Fin k, (χ i s) • u i =
              (f s - ∑ i : Fin k, (χ i s) • f (t i)) +
                ∑ i : Fin k, ((χ i s) • f (t i) - (χ i s) • u i) := by
            rw [Finset.sum_sub_distrib]; abel
          rw [this]; exact norm_add_le _ _
      _ < ε / 2 + ∑ i : Fin k, (χ i s) * (ε / (2 * (k + 1))) := by
          refine add_lt_add_of_lt_of_le (hf_bd s) ?_
          calc ‖∑ i : Fin k, ((χ i s) • f (t i) - (χ i s) • u i)‖
              ≤ ∑ i : Fin k, ‖(χ i s) • f (t i) - (χ i s) • u i‖ := norm_sum_le _ _
            _ ≤ ∑ i : Fin k, (χ i s) * (ε / (2 * (k + 1))) := Finset.sum_le_sum fun i _ => by
                rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hχ_nn i s)]
                exact mul_le_mul_of_nonneg_left (hdu i).le (hχ_nn i s)
      _ = ε / 2 + ε / (2 * (k + 1)) := by rw [← Finset.sum_mul, hχ_sum s, one_mul]
      _ < ε := by
          have : ε / (2 * (k + 1)) < ε / 2 :=
            div_lt_div_of_pos_left hε (by positivity) (by linarith)
          linarith

/-- The path Hilbert `C(unitInterval, B)`-module `C(unitInterval, E)`. -/
structure PathMod (B E : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] where
  toCM : C(unitInterval, E)

namespace PathMod

variable {B E F : Type*}
variable [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]

@[ext]
lemma ext {f g : PathMod B E} (h : ∀ t, f.toCM t = g.toCM t) : f = g := by
  cases f; cases g; congr; exact ContinuousMap.ext h

instance : AddCommGroup (PathMod B E) where
  add f g := ⟨f.toCM + g.toCM⟩
  zero := ⟨0⟩
  neg f := ⟨-f.toCM⟩
  sub f g := ⟨f.toCM - g.toCM⟩
  nsmul n f := ⟨n • f.toCM⟩
  zsmul n f := ⟨n • f.toCM⟩
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  add_comm _ _ := ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := ext fun _ => zero_nsmul _
  nsmul_succ _ _ := ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := ext fun _ => zero_zsmul _
  zsmul_succ' _ _ := ext fun _ => SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := ext fun _ => SubNegMonoid.zsmul_neg' _ _

instance : Module ℂ (PathMod B E) where
  smul c f := ⟨c • f.toCM⟩
  one_smul _ := ext fun _ => one_smul _ _
  mul_smul _ _ _ := ext fun _ => mul_smul _ _ _
  smul_zero _ := ext fun _ => smul_zero _
  smul_add _ _ _ := ext fun _ => smul_add _ _ _
  add_smul _ _ _ := ext fun _ => add_smul _ _ _
  zero_smul _ := ext fun _ => zero_smul _ _

noncomputable instance : NormedAddCommGroup (PathMod B E) :=
  NormedAddCommGroup.induced (PathMod B E) C(unitInterval, E)
    (AddMonoidHom.mk' PathMod.toCM fun _ _ => rfl)
    (fun _ _ h => ext fun t => congrFun (congrArg DFunLike.coe h) t)

instance : NormedSpace ℂ (PathMod B E) where
  norm_smul_le c f := norm_smul_le c f.toCM

instance [CompleteSpace E] : CompleteSpace (PathMod B E) := by
  let e : PathMod B E ≃ᵢ C(unitInterval, E) :=
    { toFun := PathMod.toCM
      invFun := PathMod.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := fun _ _ => rfl }
  exact e.completeSpace_iff.mpr inferInstance

instance : SMul C(unitInterval, B)ᵐᵒᵖ (PathMod B E) where
  smul b f := ⟨⟨fun t => rsmul (f.toCM t) (b.unop t),
    continuous_rsmul.comp (f.toCM.continuous.prodMk b.unop.continuous)⟩⟩

instance : Inner C(unitInterval, B)ᵐᵒᵖ (PathMod B E) where
  inner f g := MulOpposite.op
    ⟨fun t => innerR B (f.toCM t) (g.toCM t),
      continuous_innerR.comp (f.toCM.continuous.prodMk g.toCM.continuous)⟩

instance : CStarModule C(unitInterval, B)ᵐᵒᵖ (PathMod B E) where
  inner_add_right := fun {x y z} => congrArg MulOpposite.op (ContinuousMap.ext fun t =>
    innerR_add_right (x.toCM t) (y.toCM t) (z.toCM t))
  inner_self_nonneg := fun {x} => fun t => innerR_self_nonneg (x.toCM t)
  inner_self := fun {x} => by
    constructor
    · intro h
      refine ext fun t => (innerR_self_eq_zero_iff (B := B) (x.toCM t)).mp ?_
      exact congrFun (congrArg DFunLike.coe (congrArg MulOpposite.unop h)) t
    · rintro rfl
      exact congrArg MulOpposite.op (ContinuousMap.ext fun _ => innerR_zero_left 0)
  inner_op_smul_right := fun {a x y} => congrArg MulOpposite.op (ContinuousMap.ext fun t =>
    innerR_rsmul_right (x.toCM t) (y.toCM t) (a.unop t))
  inner_smul_right_complex := fun {z x y} => congrArg MulOpposite.op (ContinuousMap.ext fun t =>
    innerR_smul_right z (x.toCM t) (y.toCM t))
  star_inner := fun x y => congrArg MulOpposite.op (ContinuousMap.ext fun t =>
    star_innerR (x.toCM t) (y.toCM t))
  norm_eq_sqrt_norm_inner_self := fun x => by
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun t => ?_
      rw [norm_eq_sqrt_norm_innerR_self (B := B)]
      exact Real.sqrt_le_sqrt (ContinuousMap.norm_coe_le_norm (⟨fun s => innerR B (x.toCM s) (x.toCM s), continuous_innerR.comp (x.toCM.continuous.prodMk x.toCM.continuous)⟩ : C(unitInterval, B)) t)
    · refine Real.sqrt_le_iff.mpr ⟨norm_nonneg x.toCM, ?_⟩
      refine (ContinuousMap.norm_le _ (sq_nonneg _)).mpr fun t => ?_
      change ‖innerR B (x.toCM t) (x.toCM t)‖ ≤ ‖x.toCM‖ ^ 2
      rw [← norm_sq_eq_norm_innerR_self (B := B)]
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm x.toCM t) 2

/-- Constant path vector `t ↦ x` in `PathMod B E`. -/
def constVec (x : E) : PathMod B E := ⟨ContinuousMap.const unitInterval x⟩

@[simp]
lemma constVec_apply (x : E) (t : unitInterval) : (constVec (B := B) x).toCM t = x := rfl

lemma countablyGenerated_pathMod (hE : CountablyGenerated B E) :
    CountablyGenerated C(unitInterval, B) (PathMod B E) := by
  obtain ⟨g, hg⟩ := hE
  refine ⟨fun n => constVec (g n), ?_⟩
  let S := Submodule.span ℂ
    { y : PathMod B E | ∃ (n : ℕ) (f : C(unitInterval, B)), y = rsmul (constVec (g n)) f }
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, t, χ, hχ_nn, hχ_sum, hf_bd⟩ := exists_fin_partition_approx f.toCM (ε / 2) (by linarith)
  have happrox : ∀ i : Fin k, ∃ u ∈ Submodule.span ℂ
      { y : E | ∃ (n : ℕ) (b : B), y = rsmul (g n) b }, ‖f.toCM (t i) - u‖ < ε / (2 * (k + 1)) :=
    fun i => by
      obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp (hg (f.toCM (t i)))
        (ε / (2 * (k + 1))) (by positivity)
      exact ⟨u, hu, by simpa [dist_eq_norm] using hd⟩
  choose u hu hdu using happrox
  have hterm_mem : ∀ i : Fin k,
      (⟨⟨fun s => (χ i s) • u i, (χ i).continuous.smul continuous_const⟩⟩ : PathMod B E) ∈ S :=
    fun i => Submodule.span_induction
      (by rintro _ ⟨n, b, rfl⟩
          refine Submodule.subset_span
            ⟨n, ⟨fun s => (χ i s) • b, (χ i).continuous.smul continuous_const⟩, ?_⟩
          refine ext fun s => ?_
          change (χ i s) • rsmul (g n) b = rsmul (g n) ((χ i s) • b)
          rw [← Complex.coe_smul, ← Complex.coe_smul, rsmul_smul_right])
      (by
        have h0 : (⟨⟨fun s => (χ i s) • (0 : E), (χ i).continuous.smul continuous_const⟩⟩ : PathMod B E) = 0 :=
          ext fun s => smul_zero (χ i s)
        exact h0 ▸ S.zero_mem)
      (fun a₁ a₂ _ _ ha₁ ha₂ => by
        have hadd : (⟨⟨fun s => (χ i s) • (a₁ + a₂), (χ i).continuous.smul continuous_const⟩⟩ : PathMod B E) =
            ⟨⟨fun s => (χ i s) • a₁, (χ i).continuous.smul continuous_const⟩⟩ +
            ⟨⟨fun s => (χ i s) • a₂, (χ i).continuous.smul continuous_const⟩⟩ :=
          ext fun s => smul_add (χ i s) a₁ a₂
        exact hadd ▸ S.add_mem ha₁ ha₂)
      (fun c a _ ha => by
        have hsmul : (⟨⟨fun s => (χ i s) • (c • a), (χ i).continuous.smul continuous_const⟩⟩ : PathMod B E) =
            c • ⟨⟨fun s => (χ i s) • a, (χ i).continuous.smul continuous_const⟩⟩ :=
          ext fun s => by change (χ i s) • (c • a) = c • ((χ i s) • a); rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]
        exact hsmul ▸ S.smul_mem c ha) (hu i)
  let w : PathMod B E := ∑ i : Fin k,
    ⟨⟨fun s => (χ i s) • u i, (χ i).continuous.smul continuous_const⟩⟩
  refine ⟨w, S.sum_mem fun i _ => hterm_mem i, ?_⟩
  rw [dist_eq_norm]
  refine (ContinuousMap.norm_lt_iff _ hε).mpr fun s => ?_
  have hw : w.toCM s = ∑ i : Fin k, (χ i s) • u i := by
    have hsum_toCM : ∀ (I : Finset (Fin k)) (g : Fin k → PathMod B E),
        (∑ i ∈ I, g i).toCM = ∑ i ∈ I, (g i).toCM := fun I g => by
      classical
      induction I using Finset.induction_on with
      | empty => rfl
      | insert a I ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
    rw [show w.toCM = ∑ i : Fin k, (⟨fun r => (χ i r) • u i, (χ i).continuous.smul continuous_const⟩ : C(unitInterval, E))
      from hsum_toCM _ _]
    have hsum_ev : ∀ (I : Finset (Fin k)) (g : Fin k → C(unitInterval, E)),
        (∑ i ∈ I, g i) s = ∑ i ∈ I, g i s := fun I g => by
      classical
      induction I using Finset.induction_on with
      | empty => rfl
      | insert a I ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousMap.add_apply, ih]
    exact hsum_ev Finset.univ _
  change ‖f.toCM s - w.toCM s‖ < ε
  rw [hw]
  have hk_pos : (0 : ℝ) < k := by
    by_contra hk0
    have hk_eq : k = 0 := by exact_mod_cast (le_antisymm (not_lt.mp hk0) (Nat.cast_nonneg k))
    subst hk_eq
    have := hχ_sum 0
    simp at this
  calc ‖f.toCM s - ∑ i : Fin k, (χ i s) • u i‖
      ≤ ‖f.toCM s - ∑ i : Fin k, (χ i s) • f.toCM (t i)‖ +
          ‖∑ i : Fin k, ((χ i s) • f.toCM (t i) - (χ i s) • u i)‖ := by
        have : f.toCM s - ∑ i : Fin k, (χ i s) • u i =
            (f.toCM s - ∑ i : Fin k, (χ i s) • f.toCM (t i)) +
              ∑ i : Fin k, ((χ i s) • f.toCM (t i) - (χ i s) • u i) := by
          rw [Finset.sum_sub_distrib]; abel
        rw [this]; exact norm_add_le _ _
    _ < ε / 2 + ∑ i : Fin k, (χ i s) * (ε / (2 * (k + 1))) := by
        refine add_lt_add_of_lt_of_le (hf_bd s) ?_
        calc ‖∑ i : Fin k, ((χ i s) • f.toCM (t i) - (χ i s) • u i)‖
            ≤ ∑ i : Fin k, ‖(χ i s) • f.toCM (t i) - (χ i s) • u i‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin k, (χ i s) * (ε / (2 * (k + 1))) := Finset.sum_le_sum fun i _ => by
              rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hχ_nn i s)]
              exact mul_le_mul_of_nonneg_left (hdu i).le (hχ_nn i s)
    _ = ε / 2 + ε / (2 * (k + 1)) := by rw [← Finset.sum_mul, hχ_sum s, one_mul]
    _ < ε := by
        have : ε / (2 * (k + 1)) < ε / 2 :=
          div_lt_div_of_pos_left hε (by positivity) (by linarith)
        linarith

/-- Pointwise adjointable operator on `PathMod B E` from a norm-continuous path of adjointable
operators `T : C(unitInterval, Adjointable B E F)`. -/
noncomputable def pathOp [CompleteSpace E] [CompleteSpace F]
    (T : C(unitInterval, Adjointable B E F)) :
    Adjointable C(unitInterval, B) (PathMod B E) (PathMod B F) where
  toFun f := ⟨⟨fun t => T t (f.toCM t), by
    refine continuous_iff_continuousAt.mpr fun t₀ => ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    let M : ℝ := ‖T t₀‖ + ‖f.toCM t₀‖ + 2
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp
      ((T.continuous.prodMk f.toCM.continuous).continuousAt (x := t₀))
      (min 1 (ε / (2 * M))) (by positivity)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have h1 := h ht
    have hT : ‖T t - T t₀‖ < min 1 (ε / (2 * M)) := by
      have : dist (T t) (T t₀) ≤ dist (T t, f.toCM t) (T t₀, f.toCM t₀) := by simp [Prod.dist_eq]
      rw [dist_eq_norm] at this; exact this.trans_lt h1
    have hf : ‖f.toCM t - f.toCM t₀‖ < min 1 (ε / (2 * M)) := by
      have : dist (f.toCM t) (f.toCM t₀) ≤ dist (T t, f.toCM t) (T t₀, f.toCM t₀) := by simp [Prod.dist_eq]
      rw [dist_eq_norm] at this; exact this.trans_lt h1
    have hT_bd : ‖T t‖ ≤ ‖T t₀‖ + 1 := by
      have : ‖T t‖ ≤ ‖T t₀‖ + ‖T t - T t₀‖ := by simpa [add_sub_cancel] using norm_add_le (T t₀) (T t - T t₀)
      linarith [hT.le.trans (min_le_left _ _)]
    rw [dist_eq_norm, show T t (f.toCM t) - T t₀ (f.toCM t₀) =
        (T t - T t₀) (f.toCM t₀) + T t (f.toCM t - f.toCM t₀) by
      rw [Adjointable.sub_apply, (T t).map_sub]; abel]
    calc ‖(T t - T t₀) (f.toCM t₀) + T t (f.toCM t - f.toCM t₀)‖
        ≤ ‖T t - T t₀‖ * ‖f.toCM t₀‖ + ‖T t‖ * ‖f.toCM t - f.toCM t₀‖ :=
          (norm_add_le _ _).trans (add_le_add (Adjointable.opNorm_apply_le _ _) (Adjointable.opNorm_apply_le _ _))
      _ < (ε / (2 * M)) * M + M * (ε / (2 * M)) := by
          have ha : ‖T t - T t₀‖ < ε / (2 * M) := hT.trans_le (min_le_right _ _)
          have hb : ‖f.toCM t - f.toCM t₀‖ < ε / (2 * M) := hf.trans_le (min_le_right _ _)
          nlinarith [norm_nonneg (T t₀), norm_nonneg (f.toCM t₀), norm_nonneg (T t - T t₀),
            norm_nonneg (f.toCM t - f.toCM t₀)]
      _ = ε := by
        have h2M : 2 * M ≠ 0 := by positivity
        calc (ε / (2 * M)) * M + M * (ε / (2 * M))
            = (2 * M) * (ε / (2 * M)) := by ring
          _ = ε := mul_div_cancel₀ ε h2M⟩⟩
  adjointFun g := ⟨⟨fun t => (T t).adj (g.toCM t), by
    refine continuous_iff_continuousAt.mpr fun t₀ => ?_
    have hTadj : Continuous (fun t => (T t).adj) := Adjointable.continuous_adj.comp T.continuous
    rw [Metric.continuousAt_iff]
    intro ε hε
    let M : ℝ := ‖(T t₀).adj‖ + ‖g.toCM t₀‖ + 2
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp
      ((hTadj.prodMk g.toCM.continuous).continuousAt (x := t₀))
      (min 1 (ε / (2 * M))) (by positivity)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have h1 := h ht
    have hT : ‖(T t).adj - (T t₀).adj‖ < min 1 (ε / (2 * M)) := by
      have : dist (T t).adj (T t₀).adj ≤ dist ((T t).adj, g.toCM t) ((T t₀).adj, g.toCM t₀) := by simp [Prod.dist_eq]
      rw [dist_eq_norm] at this; exact this.trans_lt h1
    have hg : ‖g.toCM t - g.toCM t₀‖ < min 1 (ε / (2 * M)) := by
      have : dist (g.toCM t) (g.toCM t₀) ≤ dist ((T t).adj, g.toCM t) ((T t₀).adj, g.toCM t₀) := by simp [Prod.dist_eq]
      rw [dist_eq_norm] at this; exact this.trans_lt h1
    have hT_bd : ‖(T t).adj‖ ≤ ‖(T t₀).adj‖ + 1 := by
      have : ‖(T t).adj‖ ≤ ‖(T t₀).adj‖ + ‖(T t).adj - (T t₀).adj‖ := by
        simpa [add_sub_cancel] using norm_add_le (T t₀).adj ((T t).adj - (T t₀).adj)
      linarith [hT.le.trans (min_le_left _ _)]
    rw [dist_eq_norm, show (T t).adj (g.toCM t) - (T t₀).adj (g.toCM t₀) =
        ((T t).adj - (T t₀).adj) (g.toCM t₀) + (T t).adj (g.toCM t - g.toCM t₀) by
      rw [Adjointable.sub_apply, (T t).adj.map_sub]; abel]
    calc ‖((T t).adj - (T t₀).adj) (g.toCM t₀) + (T t).adj (g.toCM t - g.toCM t₀)‖
        ≤ ‖(T t).adj - (T t₀).adj‖ * ‖g.toCM t₀‖ + ‖(T t).adj‖ * ‖g.toCM t - g.toCM t₀‖ :=
          (norm_add_le _ _).trans (add_le_add (Adjointable.opNorm_apply_le _ _) (Adjointable.opNorm_apply_le _ _))
      _ < (ε / (2 * M)) * M + M * (ε / (2 * M)) := by
          have ha : ‖(T t).adj - (T t₀).adj‖ < ε / (2 * M) := hT.trans_le (min_le_right _ _)
          have hb : ‖g.toCM t - g.toCM t₀‖ < ε / (2 * M) := hg.trans_le (min_le_right _ _)
          nlinarith [norm_nonneg (T t₀).adj, norm_nonneg (g.toCM t₀),
            norm_nonneg ((T t).adj - (T t₀).adj), norm_nonneg (g.toCM t - g.toCM t₀)]
      _ = ε := by
        have h2M : 2 * M ≠ 0 := by positivity
        calc (ε / (2 * M)) * M + M * (ε / (2 * M))
            = (2 * M) * (ε / (2 * M)) := by ring
          _ = ε := mul_div_cancel₀ ε h2M⟩⟩
  inner_map_left f g := ContinuousMap.ext fun t => (T t).inner_map_left (f.toCM t) (g.toCM t)

@[simp]
lemma pathOp_apply [CompleteSpace E] [CompleteSpace F]
    (T : C(unitInterval, Adjointable B E F)) (f : PathMod B E) (t : unitInterval) :
    (pathOp T f).toCM t = T t (f.toCM t) := rfl

lemma norm_pathOp_le [CompleteSpace E] [CompleteSpace F]
    (T : C(unitInterval, Adjointable B E F)) : ‖pathOp T‖ ≤ ‖T‖ := by
  refine (Adjointable.norm_le_iff (norm_nonneg T)).mpr fun f => ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg T) (norm_nonneg f))).mpr fun t => ?_
  calc ‖T t (f.toCM t)‖ ≤ ‖T t‖ * ‖f.toCM t‖ := Adjointable.opNorm_apply_le _ _
    _ ≤ ‖T‖ * ‖f‖ := mul_le_mul (ContinuousMap.norm_coe_le_norm T t)
        (ContinuousMap.norm_coe_le_norm f.toCM t) (norm_nonneg _) (norm_nonneg _)

/-- Any norm-continuous path of compact operators defines a compact operator on `PathMod B E`. -/
lemma pathOp_mem_compact [CompleteSpace E]
    (T : C(unitInterval, Adjointable B E E))
    (hT : ∀ t, T t ∈ compactClosedStarIdeal B E) :
    pathOp T ∈ compactClosedStarIdeal C(unitInterval, B) (PathMod B E) := by
  rw [mem_compact_iff, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, t, χ, hχ_nn, hχ_sum, hT_bd⟩ := exists_fin_partition_approx T (ε / 4) (by linarith)
  have hfin : ∀ i : Fin k, ∃ R ∈ finiteRankSubmodule B E, ‖T (t i) - R‖ < ε / 4 := fun i => by
    have hi := hT (t i)
    rw [mem_compact_iff, Metric.mem_closure_iff] at hi
    obtain ⟨R, hR, hd⟩ := hi (ε / 4) (by linarith)
    exact ⟨R, hR, by simpa [dist_eq_norm] using hd⟩
  choose R hR hdR using hfin
  let mulSqrt : Fin k → Adjointable B E E → Adjointable C(unitInterval, B) (PathMod B E) (PathMod B E) :=
    fun i S =>
      { toFun := fun f => ⟨⟨fun s => (χ i s) • S (f.toCM s),
          (χ i).continuous.smul ((AddMonoidHomClass.continuous_of_bound S.toLinearMap.toAddMonoidHom ‖S‖ (Adjointable.opNorm_apply_le S)).comp f.toCM.continuous)⟩⟩
        adjointFun := fun f => ⟨⟨fun s => (χ i s) • S.adj (f.toCM s),
          (χ i).continuous.smul ((AddMonoidHomClass.continuous_of_bound S.adj.toLinearMap.toAddMonoidHom ‖S.adj‖ (Adjointable.opNorm_apply_le S.adj)).comp f.toCM.continuous)⟩⟩
        inner_map_left := fun f g => ContinuousMap.ext fun s => by
          change innerR B ((χ i s) • S (f.toCM s)) (g.toCM s) =
            innerR B (f.toCM s) ((χ i s) • S.adj (g.toCM s))
          rw [← Complex.coe_smul, ← Complex.coe_smul, innerR_smul_left, innerR_smul_right,
            Complex.star_def, Complex.conj_ofReal, show S.adj.toFun (g.toCM s) = S.adjointFun (g.toCM s) from rfl,
            S.inner_map_left] }
  have hmul_mem : ∀ (i : Fin k) (S : Adjointable B E E), S ∈ finiteRankSubmodule B E →
      mulSqrt i S ∈ finiteRankSubmodule C(unitInterval, B) (PathMod B E) := fun i S hS =>
    Submodule.span_induction (p := fun S _ => mulSqrt i S ∈ finiteRankSubmodule C(unitInterval, B) (PathMod B E))
      (by rintro _ ⟨x, y, rfl⟩
          have heq : mulSqrt i (rankOne (B := B) x y) =
              rankOne (B := C(unitInterval, B))
                (⟨⟨fun s => √(χ i s) • x, (Real.continuous_sqrt.comp (χ i).continuous).smul continuous_const⟩⟩ : PathMod B E)
                (⟨⟨fun s => √(χ i s) • y, (Real.continuous_sqrt.comp (χ i).continuous).smul continuous_const⟩⟩ : PathMod B E) :=
            Adjointable.ext fun f => ext fun s => by
              change (χ i s) • rsmul x (innerR B y (f.toCM s)) =
                rsmul (√(χ i s) • x) (innerR B (√(χ i s) • y) (f.toCM s))
              rw [← Complex.coe_smul (√(χ i s)) x, ← Complex.coe_smul (√(χ i s)) y,
                innerR_smul_left, Complex.star_def, Complex.conj_ofReal,
                rsmul_smul_left, rsmul_smul_right, smul_smul,
                ← Complex.ofReal_mul, Real.mul_self_sqrt (hχ_nn i s), Complex.coe_smul]
          rw [heq]; exact rankOne_mem_finiteRank _ _)
      (by
        have h0 : mulSqrt i 0 = 0 := Adjointable.ext fun f => ext fun s => by
          change (χ i s) • (0 : E) = 0; simp
        exact h0 ▸ (finiteRankSubmodule C(unitInterval, B) (PathMod B E)).zero_mem)
      (fun a b _ _ ha hb => by
        have hadd : mulSqrt i (a + b) = mulSqrt i a + mulSqrt i b :=
          Adjointable.ext fun f => ext fun s => by
            change (χ i s) • (a (f.toCM s) + b (f.toCM s)) = (χ i s) • a (f.toCM s) + (χ i s) • b (f.toCM s)
            exact smul_add _ _ _
        exact hadd ▸ (finiteRankSubmodule C(unitInterval, B) (PathMod B E)).add_mem ha hb)
      (fun c a _ ha => by
        have hsmul : mulSqrt i (c • a) = c • mulSqrt i a :=
          Adjointable.ext fun f => ext fun s => by
            change (χ i s) • (c • a (f.toCM s)) = c • ((χ i s) • a (f.toCM s))
            rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]
        exact hsmul ▸ (finiteRankSubmodule C(unitInterval, B) (PathMod B E)).smul_mem c ha) hS
  let Sfin := ∑ i : Fin k, mulSqrt i (R i)
  refine ⟨Sfin, (finiteRankSubmodule C(unitInterval, B) (PathMod B E)).sum_mem fun i _ => hmul_mem i (R i) (hR i), ?_⟩
  rw [dist_eq_norm]
  have hle : ‖pathOp T - Sfin‖ ≤ ε / 2 := by
    refine (Adjointable.norm_le_iff (by linarith)).mpr fun f => ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (by linarith) (norm_nonneg f))).mpr fun s => ?_
    have hsum_adj : ∀ (I : Finset (Fin k)) (G : Fin k → Adjointable B E E) (x : E),
        (∑ i ∈ I, G i) x = ∑ i ∈ I, (G i) x := fun I G x => by
      classical
      induction I using Finset.induction_on with
      | empty => rfl
      | insert a I ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Adjointable.add_apply, ih]
    have hsum_mulSqrt : ∀ (I : Finset (Fin k)) (G : Fin k → Adjointable B E E),
        ((∑ i ∈ I, mulSqrt i (G i)) f).toCM s = ∑ i ∈ I, (χ i s) • (G i (f.toCM s)) := fun I G => by
      classical
      induction I using Finset.induction_on with
      | empty => rfl
      | insert a I ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Adjointable.add_apply]
        change (mulSqrt a (G a) f).toCM s + ((∑ i ∈ I, mulSqrt i (G i)) f).toCM s = _
        rw [ih]; rfl
    have hval : ((pathOp T - Sfin) f).toCM s =
        (T s - ∑ i : Fin k, ((χ i s : ℝ) : ℂ) • R i) (f.toCM s) := by
      rw [Adjointable.sub_apply]
      change T s (f.toCM s) - (Sfin f).toCM s = _
      rw [show Sfin = ∑ i : Fin k, mulSqrt i (R i) from rfl, hsum_mulSqrt,
        Adjointable.sub_apply, hsum_adj]
      congr 1
    change ‖((pathOp T - Sfin) f).toCM s‖ ≤ (ε / 2) * ‖f‖
    rw [hval]
    have hnorm_op : ‖T s - ∑ i : Fin k, ((χ i s : ℝ) : ℂ) • R i‖ ≤ ε / 2 := by
      have hT_bd' : ‖T s - ∑ i : Fin k, ((χ i s : ℝ) : ℂ) • T (t i)‖ < ε / 4 := by
        simpa only [← Complex.coe_smul] using hT_bd s
      calc ‖T s - ∑ i : Fin k, ((χ i s : ℝ) : ℂ) • R i‖
          ≤ ‖T s - ∑ i : Fin k, ((χ i s : ℝ) : ℂ) • T (t i)‖ +
              ‖∑ i : Fin k, (((χ i s : ℝ) : ℂ) • T (t i) - ((χ i s : ℝ) : ℂ) • R i)‖ := by
            have : T s - ∑ i : Fin k, ((χ i s : ℝ) : ℂ) • R i =
                (T s - ∑ i : Fin k, ((χ i s : ℝ) : ℂ) • T (t i)) +
                  ∑ i : Fin k, (((χ i s : ℝ) : ℂ) • T (t i) - ((χ i s : ℝ) : ℂ) • R i) := by
              rw [Finset.sum_sub_distrib]; abel
            rw [this]; exact norm_add_le _ _
        _ ≤ ε / 4 + ∑ i : Fin k, (χ i s) * (ε / 4) := by
            refine add_le_add hT_bd'.le ?_
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
              rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hχ_nn i s)]
              exact mul_le_mul_of_nonneg_left (hdR i).le (hχ_nn i s))
        _ = ε / 2 := by rw [← Finset.sum_mul, hχ_sum s, one_mul]; ring
    calc ‖(T s - ∑ i : Fin k, ((χ i s : ℝ) : ℂ) • R i) (f.toCM s)‖
        ≤ ‖T s - ∑ i : Fin k, ((χ i s : ℝ) : ℂ) • R i‖ * ‖f.toCM s‖ := Adjointable.opNorm_apply_le _ _
      _ ≤ (ε / 2) * ‖f‖ := mul_le_mul hnorm_op (ContinuousMap.norm_coe_le_norm f.toCM s) (norm_nonneg _) (by linarith)
  linarith

end PathMod

/-- Half-open path Hilbert `C(unitInterval, B)`-module `{ f : PathMod B E // f 1 = 0 }`. -/
structure HalfOpenPathMod (B E : Type*)
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] where
  toPath : PathMod B E
  at_one : toPath.toCM 1 = 0

namespace HalfOpenPathMod

variable {B E F : Type*}
variable [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]

@[ext]
lemma ext {f g : HalfOpenPathMod B E} (h : f.toPath = g.toPath) : f = g := by
  cases f; cases g; congr

instance : AddCommGroup (HalfOpenPathMod B E) where
  add f g := ⟨f.toPath + g.toPath, by change f.toPath.toCM 1 + g.toPath.toCM 1 = 0; simp [f.at_one, g.at_one]⟩
  zero := ⟨0, rfl⟩
  neg f := ⟨-f.toPath, by change -f.toPath.toCM 1 = 0; simp [f.at_one]⟩
  sub f g := ⟨f.toPath - g.toPath, by change f.toPath.toCM 1 - g.toPath.toCM 1 = 0; simp [f.at_one, g.at_one]⟩
  nsmul n f := ⟨n • f.toPath, by change n • f.toPath.toCM 1 = 0; simp [f.at_one]⟩
  zsmul n f := ⟨n • f.toPath, by change n • f.toPath.toCM 1 = 0; simp [f.at_one]⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)

instance : Module ℂ (HalfOpenPathMod B E) where
  smul c f := ⟨c • f.toPath, by change c • f.toPath.toCM 1 = 0; simp [f.at_one]⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

noncomputable instance : NormedAddCommGroup (HalfOpenPathMod B E) :=
  NormedAddCommGroup.induced (HalfOpenPathMod B E) (PathMod B E)
    (AddMonoidHom.mk' HalfOpenPathMod.toPath fun _ _ => rfl)
    (fun _ _ h => ext h)

instance : NormedSpace ℂ (HalfOpenPathMod B E) where
  norm_smul_le c f := norm_smul_le c f.toPath

instance [CompleteSpace E] : CompleteSpace (HalfOpenPathMod B E) := by
  let S : Set (PathMod B E) := { f | f.toCM 1 = 0 }
  have hcont_toCM : Continuous (PathMod.toCM (B := B) (E := E)) :=
    (show Isometry (PathMod.toCM (B := B) (E := E)) from fun _ _ => rfl).continuous
  have hcl : IsClosed S := isClosed_eq ((continuous_eval_const (1 : unitInterval)).comp hcont_toCM) continuous_const
  let e : HalfOpenPathMod B E ≃ᵢ S :=
    { toFun := fun f => ⟨f.toPath, f.at_one⟩
      invFun := fun s => ⟨s.1, s.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      isometry_toFun := fun _ _ => rfl }
  have : CompleteSpace S := hcl.completeSpace_coe
  exact e.completeSpace_iff.mpr inferInstance

instance : SMul C(unitInterval, B)ᵐᵒᵖ (HalfOpenPathMod B E) where
  smul b f := ⟨b • f.toPath, by change rsmul (f.toPath.toCM 1) (b.unop 1) = 0; rw [f.at_one, rsmul_zero_left]⟩

instance : Inner C(unitInterval, B)ᵐᵒᵖ (HalfOpenPathMod B E) where
  inner f g := inner C(unitInterval, B)ᵐᵒᵖ f.toPath g.toPath

instance : CStarModule C(unitInterval, B)ᵐᵒᵖ (HalfOpenPathMod B E) where
  inner_add_right := fun {x y z} => CStarModule.inner_add_right (A := C(unitInterval, B)ᵐᵒᵖ) (x := x.toPath) (y := y.toPath) (z := z.toPath)
  inner_self_nonneg := fun {x} => CStarModule.inner_self_nonneg (A := C(unitInterval, B)ᵐᵒᵖ) (x := x.toPath)
  inner_self := fun {x} => by
    change inner C(unitInterval, B)ᵐᵒᵖ x.toPath x.toPath = 0 ↔ x = 0
    rw [CStarModule.inner_self (A := C(unitInterval, B)ᵐᵒᵖ) (x := x.toPath)]
    exact ⟨fun h => ext h, fun h => congrArg HalfOpenPathMod.toPath h⟩
  inner_op_smul_right := fun {a x y} => CStarModule.inner_op_smul_right (a := a) (x := x.toPath) (y := y.toPath)
  inner_smul_right_complex := fun {z x y} =>
    CStarModule.inner_smul_right_complex (A := C(unitInterval, B)ᵐᵒᵖ) (z := z) (x := x.toPath) (y := y.toPath)
  star_inner := fun x y => CStarModule.star_inner (A := C(unitInterval, B)ᵐᵒᵖ) x.toPath y.toPath
  norm_eq_sqrt_norm_inner_self := fun x => CStarModule.norm_eq_sqrt_norm_inner_self (A := C(unitInterval, B)ᵐᵒᵖ) x.toPath

/-- Cutoff function `t ↦ 1 - t` on `unitInterval`. -/
def rampDown : C(unitInterval, ℝ) :=
  ⟨fun t => 1 - t.val, continuous_const.sub continuous_subtype_val⟩

/-- Embed `x : E` into `HalfOpenPathMod B E` via `t ↦ (1 - t) • x`. -/
noncomputable def rampVec (x : E) : HalfOpenPathMod B E :=
  ⟨⟨⟨fun t => (1 - t.val) • x, (continuous_const.sub continuous_subtype_val).smul continuous_const⟩⟩,
    by change (1 - (1 : ℝ)) • x = 0; simp⟩

lemma countablyGenerated_halfOpenPathMod (hE : CountablyGenerated B E) :
    CountablyGenerated C(unitInterval, B) (HalfOpenPathMod B E) := by
  obtain ⟨g, hg⟩ := hE
  refine ⟨fun n => rampVec (g n), ?_⟩
  let S := Submodule.span ℂ
    { y : HalfOpenPathMod B E | ∃ (n : ℕ) (f : C(unitInterval, B)), y = rsmul (rampVec (g n)) f }
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Choose δ > 0 so ‖f(s)‖ < ε/2 for s ≥ 1 - δ, then multiply by a cutoff vanishing on [1-δ/2, 1].
  have hcont := Metric.continuousAt_iff.mp (f.toPath.toCM.continuous.continuousAt (x := 1)) (ε / 2) (by linarith)
  obtain ⟨δ, hδ, hδ_bd⟩ := hcont
  let φ : C(unitInterval, ℝ) :=
    ⟨fun s => min 1 (max 0 ((1 - δ / 2 - s.val) / (δ / 2))),
      continuous_const.min (continuous_const.max ((continuous_const.sub continuous_subtype_val).div_const _))⟩
  let q : C(unitInterval, ℝ) :=
    ⟨fun s => if s.val ≤ 1 - δ / 2 then φ s / (1 - s.val) else 0, by
      refine continuous_iff_continuousAt.mpr fun s => ?_
      by_cases hs : s.val < 1 - δ / 2
      · have hev : ∀ᶠ r in nhds s, r.val < 1 - δ / 2 :=
          (isOpen_lt continuous_subtype_val continuous_const).mem_nhds hs
        have hc : ContinuousAt (fun r : unitInterval => φ r / (1 - r.val)) s :=
          (φ.continuous.continuousAt).div
            ((continuous_const.sub continuous_subtype_val).continuousAt) (by linarith)
        exact hc.congr (hev.mono fun r hr => by simp [hr.le])
      · by_cases hs' : 1 - δ / 2 < s.val
        · have hev : ∀ᶠ r in nhds s, 1 - δ / 2 < r.val :=
            (isOpen_lt continuous_const continuous_subtype_val).mem_nhds hs'
          exact (continuousAt_const (y := (0 : ℝ))).congr (hev.mono fun r hr => by simp [not_le_of_gt hr])
        · have hseq : s.val = 1 - δ / 2 := le_antisymm (not_lt.mp hs') (not_lt.mp hs)
          have hφ0 : φ s = 0 := by simp [φ, hseq]
          rw [Metric.continuousAt_iff]
          intro η hη
          have hφc := Metric.continuousAt_iff.mp (φ.continuous.continuousAt (x := s)) ((η / 2) * (δ / 2)) (by positivity)
          obtain ⟨r, hr, hrb⟩ := hφc
          refine ⟨min r (δ / 4), by positivity, fun t ht => ?_⟩
          have ht1 : 1 - t.val ≥ δ / 4 := by
            have : |t.val - s.val| < δ / 4 := by
              simpa [Subtype.dist_eq, Real.dist_eq] using ht.trans_le (min_le_right _ _)
            linarith [(abs_lt.mp this).2]
          have htφ : |φ t| < (η / 2) * (δ / 2) := by
            have := hrb (ht.trans_le (min_le_left _ _))
            simpa [Real.dist_eq, hφ0] using this
          rw [show (if s.val ≤ 1 - δ / 2 then φ s / (1 - s.val) else 0) = 0 by simp [hφ0],
            Real.dist_eq, sub_zero]
          split_ifs
          · rw [abs_div, abs_of_pos (show 0 < 1 - t.val by linarith)]
            calc |φ t| / (1 - t.val) ≤ |φ t| / (δ / 4) := by gcongr
              _ < ((η / 2) * (δ / 2)) / (δ / 4) := by gcongr
              _ = η := by field_simp; ring
          · simpa using hη⟩
  obtain ⟨k, t, χ, hχ_nn, hχ_sum, hf_bd⟩ := exists_fin_partition_approx f.toPath.toCM (ε / 4) (by linarith)
  have happrox : ∀ i : Fin k, ∃ u ∈ Submodule.span ℂ
      { y : E | ∃ (n : ℕ) (b : B), y = rsmul (g n) b }, ‖f.toPath.toCM (t i) - u‖ < ε / (8 * (k + 1)) :=
    fun i => by
      obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp (hg (f.toPath.toCM (t i)))
        (ε / (8 * (k + 1))) (by positivity)
      exact ⟨u, hu, by simpa [dist_eq_norm] using hd⟩
  choose u hu hdu using happrox
  have hφ_one : φ 1 = 0 := by
    change min 1 (max 0 ((1 - δ / 2 - 1) / (δ / 2))) = 0
    rw [show 1 - δ / 2 - 1 = -(δ / 2) by ring, neg_div, div_self (by linarith : δ / 2 ≠ 0)]
    norm_num
  have hterm_mem : ∀ i : Fin k,
      (⟨⟨⟨fun s => (φ s * χ i s) • u i,
        (φ.continuous.mul (χ i).continuous).smul continuous_const⟩⟩,
        by change (φ 1 * χ i 1) • u i = 0; rw [hφ_one, zero_mul, zero_smul]⟩ :
        HalfOpenPathMod B E) ∈ S := fun i =>
    Submodule.span_induction (p := fun v _ =>
      (⟨⟨⟨fun s => (φ s * χ i s) • v,
        (φ.continuous.mul (χ i).continuous).smul continuous_const⟩⟩,
        by change (φ 1 * χ i 1) • v = 0; rw [hφ_one, zero_mul, zero_smul]⟩ :
        HalfOpenPathMod B E) ∈ S)
      (by rintro _ ⟨n, b, rfl⟩
          refine Submodule.subset_span
            ⟨n, ⟨fun s => (q s * χ i s) • b, (q.continuous.mul (χ i).continuous).smul continuous_const⟩, ?_⟩
          refine ext (PathMod.ext fun s => ?_)
          change (φ s * χ i s) • rsmul (g n) b = rsmul ((1 - s.val) • g n) ((q s * χ i s) • b)
          rw [← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul,
            rsmul_smul_left, rsmul_smul_right, smul_smul]
          congr 1
          have hmul : (1 - s.val) * q s = φ s := by
            change (1 - s.val) * (if s.val ≤ 1 - δ / 2 then φ s / (1 - s.val) else 0) = φ s
            by_cases hs : s.val ≤ 1 - δ / 2
            · simp only [hs, ↓reduceIte]; field_simp [show (1 - s.val) ≠ 0 by linarith]
            · simp only [hs, ↓reduceIte, mul_zero, φ]
              have : (1 - δ / 2 - s.val) / (δ / 2) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
              simp [max_eq_left this]
          have hc : ((q s * χ i s : ℝ) : ℂ) * ((1 - s.val : ℝ) : ℂ) = ((φ s * χ i s : ℝ) : ℂ) := by
            exact_mod_cast (calc q s * χ i s * (1 - s.val) = ((1 - s.val) * q s) * χ i s := by ring
              _ = φ s * χ i s := by rw [hmul])
          rw [mul_comm ((1 - s.val : ℝ) : ℂ), hc])
      (by
        have h0 : (⟨⟨⟨fun s => (φ s * χ i s) • (0 : E),
            (φ.continuous.mul (χ i).continuous).smul continuous_const⟩⟩,
            by change (φ 1 * χ i 1) • (0 : E) = 0; rw [smul_zero]⟩ : HalfOpenPathMod B E) = 0 :=
          ext (PathMod.ext fun _ => smul_zero _)
        exact h0 ▸ S.zero_mem)
      (fun a₁ a₂ _ _ ha₁ ha₂ => by
        have hadd : (⟨⟨⟨fun s => (φ s * χ i s) • (a₁ + a₂),
            (φ.continuous.mul (χ i).continuous).smul continuous_const⟩⟩,
            by change (φ 1 * χ i 1) • (a₁ + a₂) = 0; rw [hφ_one, zero_mul, zero_smul]⟩ : HalfOpenPathMod B E) =
          ⟨⟨⟨fun s => (φ s * χ i s) • a₁,
            (φ.continuous.mul (χ i).continuous).smul continuous_const⟩⟩,
            by change (φ 1 * χ i 1) • a₁ = 0; rw [hφ_one, zero_mul, zero_smul]⟩ +
          ⟨⟨⟨fun s => (φ s * χ i s) • a₂,
            (φ.continuous.mul (χ i).continuous).smul continuous_const⟩⟩,
            by change (φ 1 * χ i 1) • a₂ = 0; rw [hφ_one, zero_mul, zero_smul]⟩ :=
          ext (PathMod.ext fun _ => smul_add _ _ _)
        exact hadd ▸ S.add_mem ha₁ ha₂)
      (fun c a _ ha => by
        have hsm : (⟨⟨⟨fun s => (φ s * χ i s) • (c • a),
            (φ.continuous.mul (χ i).continuous).smul continuous_const⟩⟩,
            by change (φ 1 * χ i 1) • (c • a) = 0; rw [hφ_one, zero_mul, zero_smul]⟩ : HalfOpenPathMod B E) =
          c • ⟨⟨⟨fun s => (φ s * χ i s) • a,
            (φ.continuous.mul (χ i).continuous).smul continuous_const⟩⟩,
            by change (φ 1 * χ i 1) • a = 0; rw [hφ_one, zero_mul, zero_smul]⟩ :=
          ext (PathMod.ext fun s => by
            change (φ s * χ i s) • (c • a) = c • ((φ s * χ i s) • a)
            rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm])
        exact hsm ▸ S.smul_mem c ha) (hu i)
  let term : Fin k → HalfOpenPathMod B E := fun i =>
    ⟨⟨⟨fun s => (φ s * χ i s) • u i,
      (φ.continuous.mul (χ i).continuous).smul continuous_const⟩⟩,
      by change (φ 1 * χ i 1) • u i = 0; rw [hφ_one, zero_mul, zero_smul]⟩
  let w : HalfOpenPathMod B E := ∑ i : Fin k, term i
  refine ⟨w, S.sum_mem fun i _ => hterm_mem i, ?_⟩
  rw [dist_eq_norm]
  refine (ContinuousMap.norm_lt_iff _ hε).mpr fun s => ?_
  have hsum_val : ∀ I : Finset (Fin k), (∑ i ∈ I, term i).toPath.toCM s = ∑ i ∈ I, (φ s * χ i s) • u i := fun I => by
    classical
    induction I using Finset.induction_on with
    | empty => rfl
    | insert a I ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (term a).toPath.toCM s + (∑ i ∈ I, term i).toPath.toCM s = _
      rw [ih]; rfl
  have hw : w.toPath.toCM s = φ s • ∑ i : Fin k, (χ i s) • u i := by
    change (∑ i : Fin k, term i).toPath.toCM s = _
    rw [hsum_val, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  have hφ_mem : 0 ≤ φ s ∧ φ s ≤ 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  change ‖f.toPath.toCM s - w.toPath.toCM s‖ < ε
  rw [hw]
  calc ‖f.toPath.toCM s - φ s • ∑ i : Fin k, (χ i s) • u i‖
      ≤ ‖(1 - φ s) • f.toPath.toCM s‖ + ‖φ s • (f.toPath.toCM s - ∑ i : Fin k, (χ i s) • u i)‖ := by
        have : f.toPath.toCM s - φ s • ∑ i : Fin k, (χ i s) • u i =
            (1 - φ s) • f.toPath.toCM s + φ s • (f.toPath.toCM s - ∑ i : Fin k, (χ i s) • u i) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [this]; exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add ?_ ?_
        · rw [norm_smul, Real.norm_of_nonneg (by linarith [hφ_mem.2])]
          by_cases h1 : s.val ≤ 1 - δ
          · have hφ1 : φ s = 1 := by
              have : 1 ≤ (1 - δ / 2 - s.val) / (δ / 2) := (le_div_iff₀ (by linarith)).mpr (by linarith)
              simp [φ, max_eq_right (le_trans zero_le_one this), min_eq_left this]
            simp [hφ1]; linarith
          · have hfs : ‖f.toPath.toCM s‖ < ε / 2 := by
              have hds : dist s 1 < δ := by
                change |s.val - 1| < δ
                rw [abs_of_nonpos (by linarith [s.2.2])]; linarith
              simpa [dist_eq_norm, f.at_one] using hδ_bd hds
            nlinarith [hφ_mem.1, norm_nonneg (f.toPath.toCM s)]
        · rw [norm_smul, Real.norm_of_nonneg hφ_mem.1]
          have hrest : ‖f.toPath.toCM s - ∑ i : Fin k, (χ i s) • u i‖ < ε / 2 := by
            calc ‖f.toPath.toCM s - ∑ i : Fin k, (χ i s) • u i‖
                ≤ ‖f.toPath.toCM s - ∑ i : Fin k, (χ i s) • f.toPath.toCM (t i)‖ +
                    ‖∑ i : Fin k, ((χ i s) • f.toPath.toCM (t i) - (χ i s) • u i)‖ := by
                  have : f.toPath.toCM s - ∑ i : Fin k, (χ i s) • u i =
                      (f.toPath.toCM s - ∑ i : Fin k, (χ i s) • f.toPath.toCM (t i)) +
                        ∑ i : Fin k, ((χ i s) • f.toPath.toCM (t i) - (χ i s) • u i) := by
                    rw [Finset.sum_sub_distrib]; abel
                  rw [this]; exact norm_add_le _ _
              _ < ε / 4 + ∑ i : Fin k, (χ i s) * (ε / (8 * (k + 1))) := by
                  refine add_lt_add_of_lt_of_le (hf_bd s) ?_
                  calc ‖∑ i : Fin k, ((χ i s) • f.toPath.toCM (t i) - (χ i s) • u i)‖
                      ≤ ∑ i : Fin k, ‖(χ i s) • f.toPath.toCM (t i) - (χ i s) • u i‖ := norm_sum_le _ _
                    _ ≤ ∑ i : Fin k, (χ i s) * (ε / (8 * (k + 1))) := Finset.sum_le_sum fun i _ => by
                        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hχ_nn i s)]
                        exact mul_le_mul_of_nonneg_left (hdu i).le (hχ_nn i s)
              _ = ε / 4 + ε / (8 * (k + 1)) := by rw [← Finset.sum_mul, hχ_sum s, one_mul]
              _ < ε / 2 := by
                  have : ε / (8 * (k + 1)) < ε / 4 :=
                    div_lt_div_of_pos_left hε (by norm_num) (by
                      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                      linarith)
                  linarith
          nlinarith [hφ_mem.2, norm_nonneg (f.toPath.toCM s - ∑ i : Fin k, (χ i s) • u i)]
    _ = ε := add_halves ε

/-- Operator on `HalfOpenPathMod B E` induced by a constant operator `T : Adjointable B E E`. -/
noncomputable def constOp [CompleteSpace E] (T : Adjointable B E E) :
    Adjointable C(unitInterval, B) (HalfOpenPathMod B E) (HalfOpenPathMod B E) where
  toFun f := ⟨PathMod.pathOp (ContinuousMap.const unitInterval T) f.toPath,
    by change T (f.toPath.toCM 1) = 0; rw [f.at_one, T.map_zero]⟩
  adjointFun f := ⟨PathMod.pathOp (ContinuousMap.const unitInterval T.adj) f.toPath,
    by change T.adj (f.toPath.toCM 1) = 0; rw [f.at_one, T.adj.map_zero]⟩
  inner_map_left f g :=
    ContinuousMap.ext fun t => T.inner_map_left (f.toPath.toCM t) (g.toPath.toCM t)

end HalfOpenPathMod

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]

noncomputable def pushforward_pathMod_evalEquivAux [CompleteSpace E] (t : unitInterval) :
    { U : AdjointableEquiv B
        (Pushforward C(unitInterval, B) B (PathMod B E) (evalHom B t)) E //
      ∀ (p : PathMod B E) (b : B), U (pushTmul (evalHom B t) p b) = rsmul (p.toCM t) b } := by
  let L : PathMod B E →ₗ[ℂ] B →ₗ[ℂ] E :=
    { toFun := fun f =>
        { toFun := fun b => rsmul (f.toCM t) b
          map_add' := fun _ _ => rsmul_add_right _ _ _
          map_smul' := fun c _ => rsmul_smul_right c _ _ }
      map_add' := fun _ _ => LinearMap.ext fun _ => rsmul_add_left _ _ _
      map_smul' := fun c _ => LinearMap.ext fun _ => rsmul_smul_left c _ _ }
  obtain ⟨f, hf_tmul, hf_inner, hf_rsmul⟩ := pushforwardLift (evalHom B t) L fun x₁ x₂ b₁ b₂ => by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, innerR_rsmul_left, innerR_rsmul_right, mul_assoc]
    rfl
  refine ⟨equivOfIsometryDenseRange f hf_inner hf_rsmul ?_, hf_tmul⟩
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (tendsto_rsmul_self_approx (B := B) x) ε hε
  let b : B := cfcₙ (fun t : ℝ => t / (t + ((k + 1 : ℕ) : ℝ)⁻¹)) (innerR B x x)
  refine ⟨f (pushTmul (evalHom B t) (PathMod.constVec x) b), ⟨_, rfl⟩, ?_⟩
  rw [hf_tmul]
  simpa [L, dist_comm, b] using hk k (le_refl k)

/-- Fiber isomorphism `PathMod B E ⊗_{eval_t} B ≃_u E`. -/
noncomputable def pushforward_pathMod_evalEquiv [CompleteSpace E] (t : unitInterval) :
    AdjointableEquiv B
      (Pushforward C(unitInterval, B) B (PathMod B E) (evalHom B t)) E :=
  (pushforward_pathMod_evalEquivAux (B := B) (E := E) t).1

@[simp]
lemma pushforward_pathMod_evalEquiv_tmul [CompleteSpace E] (t : unitInterval)
    (p : PathMod B E) (b : B) :
    pushforward_pathMod_evalEquiv (B := B) (E := E) t (pushTmul (evalHom B t) p b) =
      rsmul (p.toCM t) b :=
  (pushforward_pathMod_evalEquivAux (B := B) (E := E) t).2 p b

noncomputable def pushforward_halfOpenPathMod_eval0EquivAux [CompleteSpace E] :
    { U : AdjointableEquiv B
        (Pushforward C(unitInterval, B) B (HalfOpenPathMod B E) (evalHom B 0)) E //
      ∀ (p : HalfOpenPathMod B E) (b : B), U (pushTmul (evalHom B 0) p b) = rsmul (p.toPath.toCM 0) b } := by
  let L : HalfOpenPathMod B E →ₗ[ℂ] B →ₗ[ℂ] E :=
    { toFun := fun f =>
        { toFun := fun b => rsmul (f.toPath.toCM 0) b
          map_add' := fun _ _ => rsmul_add_right _ _ _
          map_smul' := fun c _ => rsmul_smul_right c _ _ }
      map_add' := fun _ _ => LinearMap.ext fun _ => rsmul_add_left _ _ _
      map_smul' := fun c _ => LinearMap.ext fun _ => rsmul_smul_left c _ _ }
  obtain ⟨f, hf_tmul, hf_inner, hf_rsmul⟩ := pushforwardLift (evalHom B 0) L fun x₁ x₂ b₁ b₂ => by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, innerR_rsmul_left, innerR_rsmul_right, mul_assoc]
    rfl
  refine ⟨equivOfIsometryDenseRange f hf_inner hf_rsmul ?_, hf_tmul⟩
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (tendsto_rsmul_self_approx (B := B) x) ε hε
  let b : B := cfcₙ (fun t : ℝ => t / (t + ((k + 1 : ℕ) : ℝ)⁻¹)) (innerR B x x)
  refine ⟨f (pushTmul (evalHom B 0) (HalfOpenPathMod.rampVec x) b), ⟨_, rfl⟩, ?_⟩
  rw [hf_tmul]
  simpa [HalfOpenPathMod.rampVec, L, dist_comm, b] using hk k (le_refl k)

/-- Fiber isomorphism `HalfOpenPathMod B E ⊗_{eval_0} B ≃_u E`. -/
noncomputable def pushforward_halfOpenPathMod_eval0Equiv [CompleteSpace E] :
    AdjointableEquiv B
      (Pushforward C(unitInterval, B) B (HalfOpenPathMod B E) (evalHom B 0)) E :=
  (pushforward_halfOpenPathMod_eval0EquivAux (B := B) (E := E)).1

@[simp]
lemma pushforward_halfOpenPathMod_eval0Equiv_tmul [CompleteSpace E]
    (p : HalfOpenPathMod B E) (b : B) :
    pushforward_halfOpenPathMod_eval0Equiv (B := B) (E := E) (pushTmul (evalHom B 0) p b) =
      rsmul (p.toPath.toCM 0) b :=
  (pushforward_halfOpenPathMod_eval0EquivAux (B := B) (E := E)).2 p b

/-- At `t = 1`, the fiber of `HalfOpenPathMod B E` is trivial (`Subsingleton`). -/
lemma subsingleton_pushforward_halfOpenPathMod_eval1 [CompleteSpace E] :
    Subsingleton (Pushforward C(unitInterval, B) B (HalfOpenPathMod B E) (evalHom B 1)) := by
  refine ⟨fun x y => ?_⟩
  have hz : ∀ u : Pushforward C(unitInterval, B) B (HalfOpenPathMod B E) (evalHom B 1), u = 0 :=
    pushforward_induction (evalHom B 1) (isClosed_eq continuous_id continuous_const) fun q => by
      obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      induction t using TensorProduct.inductionOn with
      | add a b ih₁ ih₂ => rw [Submodule.Quotient.mk_add, pushCoe_add, ih₁, ih₂, add_zero]
      | tmul f b =>
        exact norm_eq_zero.mp (by
          rw [show pushCoe (evalHom B 1) (Submodule.Quotient.mk (f ⊗ₜ[ℂ] b)) =
            pushTmul (evalHom B 1) f b from rfl, norm_eq_sqrt_norm_pushInner_self, pushInner_tmul]
          rw [show (evalHom B 1) (innerR C(unitInterval, B) f f) = innerR B (f.toPath.toCM 1) (f.toPath.toCM 1) from rfl]
          simp [f.at_one])
  rw [hz x, hz y]

end PathModules

/-! ### Fiber evaluation maps and gluing of `C(unitInterval, B)`-modules -/

section FiberAndGlue

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Element-wise approximate unit with pointwise contractivity `e_k^* ⟨x,x⟩ e_k ≤ ⟨x,x⟩`
for any Hilbert `C(unitInterval, B)`-module element `x`. -/
lemma exists_contractive_approx_unit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E]
    (x : E) :
    ∃ e : ℕ → C(unitInterval, B),
      (∀ k, IsSelfAdjoint (e k)) ∧
      (∀ k s, star (e k s) * innerR C(unitInterval, B) x x s * e k s ≤
        innerR C(unitInterval, B) x x s) ∧
      Filter.Tendsto (fun k => rsmul x (e k)) Filter.atTop (nhds x) := by
  let a : C(unitInterval, B) := innerR C(unitInterval, B) x x
  have ha_nn : 0 ≤ a := innerR_self_nonneg x
  let f : ℕ → ℝ → ℝ := fun k r => r / (r + 1 / ((k : ℝ) + 1))
  let e : ℕ → C(unitInterval, B) := fun k => cfcₙ (f k) a
  have hspec_nn : ∀ r ∈ quasispectrum ℝ a, 0 ≤ r := fun r hr =>
    quasispectrum_nonneg_of_nonneg a ha_nn r hr
  have hf_cont : ∀ k, ContinuousOn (f k) (quasispectrum ℝ a) := fun k r hr => by
    have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hden : r + 1 / ((k : ℝ) + 1) ≠ 0 := by linarith [hspec_nn r hr]
    exact (continuousAt_id.div (continuousAt_id.add continuousAt_const) hden).continuousWithinAt
  have hf_zero : ∀ k, f k 0 = 0 := fun k => by simp [f]
  refine ⟨e, ?_, ?_, ?_⟩
  · intro k
    exact cfcₙ_predicate (f k) a
  · intro k s
    have hle : star (e k) * a * e k ≤ a := by
      have hsa : star (e k) = e k := cfcₙ_predicate (f k) a
      rw [hsa]
      have h1 : e k * a * e k = cfcₙ (fun r => f k r * r * f k r) a := by
        have hmul1 : e k * a = cfcₙ (fun r => f k r * r) a := by
          conv_lhs => arg 2; rw [← cfcₙ_id ℝ a]
          exact (cfcₙ_mul (f k) id a (hf_cont k) (hf_zero k) continuousOn_id rfl).symm
        rw [hmul1]
        exact (cfcₙ_mul (fun r => f k r * r) (f k) a
          ((hf_cont k).mul continuousOn_id) (by simp [hf_zero k]) (hf_cont k) (hf_zero k)).symm
      rw [h1]
      conv_rhs => rw [← cfcₙ_id ℝ a]
      refine cfcₙ_mono (fun r hr => ?_) (a := a)
      have hr0 := hspec_nn r hr
      have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hfl : 0 ≤ f k r ∧ f k r ≤ 1 :=
        ⟨div_nonneg hr0 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
      change f k r * r * f k r ≤ r
      have hsq : f k r ^ 2 ≤ 1 := by nlinarith [hfl.1, hfl.2]
      calc f k r * r * f k r = r * f k r ^ 2 := by ring
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hsq hr0
        _ = r := mul_one r
    exact hle s
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (4 * ε ^ 2))
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    let δ : ℝ := 1 / ((k : ℝ) + 1)
    have hsq_eq : innerR C(unitInterval, B) (x - rsmul x (e k)) (x - rsmul x (e k)) =
        cfcₙ (fun r => r * (δ / (r + δ)) ^ 2) a := by
      have hsa : star (e k) = e k := cfcₙ_predicate (f k) a
      rw [innerR_sub_left, innerR_sub_right, innerR_sub_right,
        innerR_rsmul_left, innerR_rsmul_right, innerR_rsmul_left, innerR_rsmul_right, hsa]
      have hae : a * e k = cfcₙ (fun r => r * f k r) a := by
        conv_lhs => arg 1; rw [← cfcₙ_id ℝ a]
        exact (cfcₙ_mul id (f k) a continuousOn_id rfl (hf_cont k) (hf_zero k)).symm
      have hea : e k * a = cfcₙ (fun r => f k r * r) a := by
        conv_lhs => arg 2; rw [← cfcₙ_id ℝ a]
        exact (cfcₙ_mul (f k) id a (hf_cont k) (hf_zero k) continuousOn_id rfl).symm
      have heae : e k * a * e k = cfcₙ (fun r => f k r * r * f k r) a := by
        rw [hea]
        exact (cfcₙ_mul (fun r => f k r * r) (f k) a
          ((hf_cont k).mul continuousOn_id) (by simp [hf_zero k]) (hf_cont k) (hf_zero k)).symm
      change a - a * e k - (e k * a - e k * (a * e k)) = _
      rw [show e k * (a * e k) = e k * a * e k from (mul_assoc _ _ _).symm]
      rw [heae, hae, hea]
      conv_lhs => arg 1; arg 1; rw [← cfcₙ_id ℝ a]
      rw [← cfcₙ_sub id (fun r => r * f k r) a continuousOn_id rfl
            (continuousOn_id.mul (hf_cont k)) (by simp [hf_zero k]),
        ← cfcₙ_sub (fun r => f k r * r) (fun r => f k r * r * f k r) a
          ((hf_cont k).mul continuousOn_id) (by simp [hf_zero k])
          (((hf_cont k).mul continuousOn_id).mul (hf_cont k)) (by simp [hf_zero k]),
        ← cfcₙ_sub (fun r => id r - r * f k r) (fun r => f k r * r - f k r * r * f k r) a
          (continuousOn_id.sub (continuousOn_id.mul (hf_cont k))) (by simp [hf_zero k])
          (((hf_cont k).mul continuousOn_id).sub (((hf_cont k).mul continuousOn_id).mul (hf_cont k)))
          (by simp [hf_zero k])]
      refine cfcₙ_congr (a := a) fun r hr => ?_
      have hr0 := hspec_nn r hr
      have hden : r + δ ≠ 0 := by linarith
      have hden2 : 1 + r + r * (k : ℝ) ≠ 0 := by linarith [mul_nonneg hr0 (Nat.cast_nonneg k)]
      dsimp only [f, id_eq, δ]; field_simp [hden, hden2]; ring
    have hnorm_le : ‖x - rsmul x (e k)‖ ^ 2 ≤ δ / 4 := by
      rw [norm_sq_eq_norm_innerR_self (B := C(unitInterval, B)), hsq_eq]
      refine norm_cfcₙ_le fun r hr => ?_
      have hr0 := hspec_nn r hr
      have hden : 0 < r + δ := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      rw [div_pow, ← mul_div_assoc, show (r + δ) ^ 2 = r * δ * 2 + r ^ 2 + δ ^ 2 by ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (r - δ)]
    have hδ_lt : δ / 4 < ε ^ 2 := by
      have hk1 : (1 : ℝ) / (4 * ε ^ 2) < (k : ℝ) + 1 := by
        have : (N : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      dsimp only [δ]
      rw [div_div, div_lt_iff₀ (by positivity : (0 : ℝ) < ((k : ℝ) + 1) * 4)]
      have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ε ^ 2)).mp hk1
      linarith
    nlinarith [norm_nonneg (x - rsmul x (e k))]

/-- Scalar-valued action of `C(unitInterval, ℝ)` on any complete Hilbert `C(unitInterval, B)`-module. -/
noncomputable def realPathSmul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (φ : C(unitInterval, ℝ)) (x : E) : E :=
  let e := Classical.choose (exists_contractive_approx_unit (B := B) x)
  Filter.limUnder Filter.atTop fun k =>
    rsmul x (⟨fun t => (φ t) • (e k t), φ.continuous.smul (e k).continuous⟩ : C(unitInterval, B))

lemma tendsto_realPathSmul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (φ : C(unitInterval, ℝ)) (x : E) :
    let e := Classical.choose (exists_contractive_approx_unit (B := B) x)
    Filter.Tendsto (fun k => rsmul x (⟨fun t => (φ t) • (e k t), φ.continuous.smul (e k).continuous⟩ : C(unitInterval, B)))
      Filter.atTop (nhds (realPathSmul (B := B) φ x)) := by
  intro e
  have he := Classical.choose_spec (exists_contractive_approx_unit (B := B) x)
  let seq : ℕ → E := fun k => rsmul x (⟨fun t => (φ t) • (e k t), φ.continuous.smul (e k).continuous⟩ : C(unitInterval, B))
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp he.2.2.cauchySeq
      (ε / (‖φ‖ + 1)) (by positivity)
    refine ⟨N, fun j hj k hk => ?_⟩
    rw [dist_eq_norm]
    have hdiff : ‖seq j - seq k‖ ≤ ‖φ‖ * ‖rsmul x (e j) - rsmul x (e k)‖ := by
      have hsq : ‖seq j - seq k‖ ^ 2 ≤ (‖φ‖ * ‖rsmul x (e j) - rsmul x (e k)‖) ^ 2 := by
        rw [norm_sq_eq_norm_innerR_self (B := C(unitInterval, B)) (seq j - seq k), mul_pow,
          norm_sq_eq_norm_innerR_self (B := C(unitInterval, B)) (rsmul x (e j) - rsmul x (e k))]
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
        have heq : innerR C(unitInterval, B) (seq j - seq k) (seq j - seq k) s =
            ((φ s) ^ 2) • innerR C(unitInterval, B) (rsmul x (e j) - rsmul x (e k))
              (rsmul x (e j) - rsmul x (e k)) s := by
          have hs1 : seq j - seq k = rsmul x (⟨fun t => (φ t) • (e j t - e k t),
              φ.continuous.smul ((e j).continuous.sub (e k).continuous)⟩ : C(unitInterval, B)) := by
            rw [← rsmul_sub_right]; congr 1; ext t; simp [smul_sub]
          have hs2 : rsmul x (e j) - rsmul x (e k) = rsmul x (e j - e k) := (rsmul_sub_right _ _ _).symm
          rw [hs1, hs2, innerR_rsmul_left, innerR_rsmul_right, innerR_rsmul_left, innerR_rsmul_right]
          simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.coe_mk,
            ContinuousMap.sub_apply]
          rw [← mul_assoc, ← mul_assoc]
          rw [← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
            smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, ← Complex.coe_smul]
          congr 1; push_cast; ring
        rw [heq, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        have hφs : φ s ^ 2 ≤ ‖φ‖ ^ 2 := by
          have h := pow_le_pow_left₀ (abs_nonneg (φ s))
            (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm φ s) 2
          rwa [sq_abs] at h
        exact mul_le_mul hφs
          (ContinuousMap.norm_coe_le_norm _ s) (norm_nonneg _) (sq_nonneg _)
      nlinarith [norm_nonneg (seq j - seq k), mul_nonneg (norm_nonneg φ) (norm_nonneg (rsmul x (e j) - rsmul x (e k)))]
    have hjk : ‖rsmul x (e j) - rsmul x (e k)‖ < ε / (‖φ‖ + 1) := by
      simpa [dist_eq_norm] using hN j hj k hk
    calc ‖seq j - seq k‖ ≤ ‖φ‖ * ‖rsmul x (e j) - rsmul x (e k)‖ := hdiff
      _ < (‖φ‖ + 1) * (ε / (‖φ‖ + 1)) := by
          nlinarith [norm_nonneg φ, norm_nonneg (rsmul x (e j) - rsmul x (e k))]
      _ = ε := by field_simp
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : realPathSmul (B := B) φ x = y := hy.limUnder_eq
  rwa [hlim]

lemma innerR_realPathSmul_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (φ : C(unitInterval, ℝ)) (x y : E) (s : unitInterval) :
    innerR C(unitInterval, B) (realPathSmul (B := B) φ x) y s =
      (φ s) • innerR C(unitInterval, B) x y s := by
  have hx := Classical.choose_spec (exists_contractive_approx_unit (B := B) x)
  have ht1 := tendsto_realPathSmul (B := B) φ x
  have h1 : Filter.Tendsto (fun k => innerR C(unitInterval, B)
      (rsmul x (⟨fun t => (φ t) • (Classical.choose (exists_contractive_approx_unit (B := B) x) k t),
        φ.continuous.smul (Classical.choose (exists_contractive_approx_unit (B := B) x) k).continuous⟩ :
          C(unitInterval, B))) y s)
      Filter.atTop (nhds (innerR C(unitInterval, B) (realPathSmul (B := B) φ x) y s)) :=
    ((continuous_eval_const s).comp
      (continuous_innerR.comp (continuous_id.prodMk continuous_const))).continuousAt.tendsto.comp ht1
  have h2 : Filter.Tendsto (fun k => (φ s) • innerR C(unitInterval, B)
      (rsmul x (Classical.choose (exists_contractive_approx_unit (B := B) x) k)) y s)
      Filter.atTop (nhds ((φ s) • innerR C(unitInterval, B) x y s)) :=
    ((continuous_const.smul (continuous_eval_const s)).comp
      (continuous_innerR.comp (continuous_id.prodMk continuous_const))).continuousAt.tendsto.comp hx.2.2
  have heq : ∀ k, innerR C(unitInterval, B)
      (rsmul x (⟨fun t => (φ t) • (Classical.choose (exists_contractive_approx_unit (B := B) x) k t),
        φ.continuous.smul (Classical.choose (exists_contractive_approx_unit (B := B) x) k).continuous⟩ :
          C(unitInterval, B))) y s =
      (φ s) • innerR C(unitInterval, B)
        (rsmul x (Classical.choose (exists_contractive_approx_unit (B := B) x) k)) y s := fun k => by
    rw [innerR_rsmul_left, innerR_rsmul_left]
    change star ((φ s) • _) * innerR C(unitInterval, B) x y s = _
    rw [← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
      smul_mul_assoc, Complex.coe_smul]; rfl
  exact tendsto_nhds_unique h1 (h2.congr fun k => (heq k).symm)

lemma innerR_realPathSmul_right {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (φ : C(unitInterval, ℝ)) (x y : E) (s : unitInterval) :
    innerR C(unitInterval, B) x (realPathSmul (B := B) φ y) s =
      (φ s) • innerR C(unitInterval, B) x y s := by
  have h := congrArg star (innerR_realPathSmul_left (B := B) φ y x s)
  have hs1 : star (innerR C(unitInterval, B) (realPathSmul (B := B) φ y) x s) =
      innerR C(unitInterval, B) x (realPathSmul (B := B) φ y) s :=
    congrArg (fun f : C(unitInterval, B) => f s)
      (star_innerR (B := C(unitInterval, B)) (realPathSmul (B := B) φ y) x)
  have hs2 : star (innerR C(unitInterval, B) y x s) =
      innerR C(unitInterval, B) x y s :=
    congrArg (fun f : C(unitInterval, B) => f s)
      (star_innerR (B := C(unitInterval, B)) y x)
  rw [hs1, ← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
    Complex.coe_smul, hs2] at h
  exact h

lemma norm_realPathSmul_self_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (φ : C(unitInterval, ℝ)) (x : E) :
    ∀ s, ‖innerR C(unitInterval, B) (realPathSmul (B := B) φ x) (realPathSmul (B := B) φ x) s‖ ≤
      (φ s) ^ 2 * ‖innerR C(unitInterval, B) x x s‖ := fun s => by
  rw [innerR_realPathSmul_left, innerR_realPathSmul_right, smul_smul, ← sq,
    norm_smul, Real.norm_of_nonneg (sq_nonneg _)]

/-- Fiber null submodule `N_t = { x ∈ E | ⟨x, x⟩(t) = 0 }` of a complete Hilbert `C(unitInterval, B)`-module. -/
def fiberNull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E]
    (t : unitInterval) : Submodule ℂ E where
  carrier := { x | innerR C(unitInterval, B) x x t = 0 }
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change innerR C(unitInterval, B) x x t = 0 at hx
    change innerR C(unitInterval, B) y y t = 0 at hy
    have h0' : innerR C(unitInterval, B) y x t = 0 := by
      have h := innerR_self_mul_self_le (B := C(unitInterval, B)) y x
      have hst : star (innerR C(unitInterval, B) y x t) = innerR C(unitInterval, B) x y t :=
        congrArg (fun f : C(unitInterval, B) => f t) (star_innerR (B := C(unitInterval, B)) y x)
      have ht : star (innerR C(unitInterval, B) y x t) * innerR C(unitInterval, B) y x t ≤ 0 := by
        rw [hst]; simpa [hx] using h t
      have hzero := le_antisymm ht (star_mul_self_nonneg _)
      have : ‖innerR C(unitInterval, B) y x t‖ = 0 := by
        have := congrArg norm hzero
        rw [CStarRing.norm_star_mul_self, norm_zero] at this
        nlinarith [norm_nonneg (innerR C(unitInterval, B) y x t)]
      exact norm_eq_zero.mp this
    have h0 : innerR C(unitInterval, B) x y t = 0 := by
      have hst : star (innerR C(unitInterval, B) y x t) = innerR C(unitInterval, B) x y t :=
        congrArg (fun f : C(unitInterval, B) => f t) (star_innerR (B := C(unitInterval, B)) y x)
      rw [← hst, h0', star_zero]
    change innerR C(unitInterval, B) (x + y) (x + y) t = 0
    rw [innerR_add_left, innerR_add_right, innerR_add_right]
    change innerR C(unitInterval, B) x x t + innerR C(unitInterval, B) x y t +
      (innerR C(unitInterval, B) y x t + innerR C(unitInterval, B) y y t) = 0
    rw [hx, hy, h0, h0']; simp
  smul_mem' c x hx := by
    change innerR C(unitInterval, B) x x t = 0 at hx
    change (innerR C(unitInterval, B) (c • x) (c • x)) t = 0
    rw [innerR_smul_left, innerR_smul_right]
    change star c • (c • innerR C(unitInterval, B) x x t) = 0
    rw [hx]; simp

/-- Exact norm bound on `x - realPathSmul (1 - φ) x` for fiber quotient completeness. -/
lemma norm_fiber_quot_approx {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (x : E) (t : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ fiberNull (B := B) (E := E) t, ‖x - y‖ ≤ √(‖innerR C(unitInterval, B) x x t‖ + ε) := by
  have hcont := Metric.continuousAt_iff.mp
    ((innerR C(unitInterval, B) x x).continuous.continuousAt (x := t)) ε hε
  obtain ⟨δ, hδ, hδ_bd⟩ := hcont
  let φ : C(unitInterval, ℝ) :=
    ⟨fun s => max 0 (1 - |s.val - t.val| / δ),
      continuous_const.max (continuous_const.sub
        (((continuous_subtype_val.sub continuous_const).abs).div_const δ))⟩
  let ψ : C(unitInterval, ℝ) := ⟨fun s => 1 - φ s, continuous_const.sub φ.continuous⟩
  have hφ_mem : ∀ s, 0 ≤ φ s ∧ φ s ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (s.val - t.val)) hδ.le])⟩
  have hφ_t : φ t = 1 := by simp [φ]
  have hφ_out : ∀ s : unitInterval, δ ≤ |s.val - t.val| → φ s = 0 := fun s hs => by
    simp [φ, max_eq_left (show 1 - |s.val - t.val| / δ ≤ 0 by linarith [(one_le_div hδ).mpr hs])]
  let y : E := realPathSmul (B := B) ψ x
  refine ⟨y, ?_, ?_⟩
  · change innerR C(unitInterval, B) y y t = 0
    rw [innerR_realPathSmul_left, innerR_realPathSmul_right]
    simp [ψ, hφ_t]
  · have hxy_inner : ∀ s, innerR C(unitInterval, B) (x - y) (x - y) s =
        ((φ s) ^ 2) • innerR C(unitInterval, B) x x s := fun s => by
      rw [innerR_sub_left, innerR_sub_right, innerR_sub_right]
      change innerR C(unitInterval, B) x x s - innerR C(unitInterval, B) x y s -
        (innerR C(unitInterval, B) y x s - innerR C(unitInterval, B) y y s) = _
      rw [innerR_realPathSmul_left, innerR_realPathSmul_right,
        innerR_realPathSmul_left, innerR_realPathSmul_right]
      have hψ : ψ s = 1 - φ s := rfl
      rw [smul_smul, hψ, ← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul]
      conv_lhs => arg 1; arg 1; rw [show innerR C(unitInterval, B) x x s =
        (1 : ℂ) • innerR C(unitInterval, B) x x s from (one_smul _ _).symm]
      rw [← sub_smul, ← sub_smul, ← sub_smul]; congr 1; push_cast; ring
    have hsq : ‖x - y‖ ^ 2 ≤ ‖innerR C(unitInterval, B) x x t‖ + ε := by
      rw [norm_sq_eq_norm_innerR_self (B := C(unitInterval, B))]
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
      rw [hxy_inner s, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hs : |s.val - t.val| < δ
      · have hbd : ‖innerR C(unitInterval, B) x x s‖ ≤ ‖innerR C(unitInterval, B) x x t‖ + ε := by
          have := hδ_bd (show dist s t < δ by simpa [Subtype.dist_eq, Real.dist_eq] using hs)
          rw [dist_eq_norm] at this
          have htri : ‖innerR C(unitInterval, B) x x s‖ ≤ ‖innerR C(unitInterval, B) x x t‖ +
              ‖innerR C(unitInterval, B) x x s - innerR C(unitInterval, B) x x t‖ := by
            simpa [add_sub_cancel] using norm_add_le (innerR C(unitInterval, B) x x t)
              (innerR C(unitInterval, B) x x s - innerR C(unitInterval, B) x x t)
          linarith
        have hφ2 : (φ s) ^ 2 ≤ 1 := by nlinarith [hφ_mem s]
        nlinarith [norm_nonneg (innerR C(unitInterval, B) x x s), sq_nonneg (φ s)]
      · push Not at hs
        rw [hφ_out s hs]; simp; positivity
    exact Real.le_sqrt_of_sq_le hsq

noncomputable def fiberMapFun {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (t : unitInterval) (x : E) : Pushforward C(unitInterval, B) B E (evalHom B t) :=
  let e := Classical.choose (exists_contractive_approx_unit (B := B) x)
  Filter.limUnder Filter.atTop fun k => pushTmul (evalHom B t) x (e k t)

private lemma tendsto_fiberMapFun {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (t : unitInterval) (x : E) :
    Filter.Tendsto (fun k =>
      pushTmul (evalHom B t) x
        ((Classical.choose (exists_contractive_approx_unit (B := B) x)) k t))
      Filter.atTop (nhds (fiberMapFun (B := B) t x)) := by
  let e := Classical.choose (exists_contractive_approx_unit (B := B) x)
  have he := Classical.choose_spec (exists_contractive_approx_unit (B := B) x)
  have hc : CauchySeq (fun k => pushTmul (evalHom B t) x (e k t)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp he.2.2.cauchySeq ε hε
    refine ⟨N, fun j hj k hk => ?_⟩
    rw [dist_eq_norm]
    have hsub : pushTmul (evalHom B t) x (e j t) - pushTmul (evalHom B t) x (e k t) =
        pushTmul (evalHom B t) x (e j t - e k t) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, pushTmul_add_right, show -e k t = (-1 : ℂ) • e k t by simp,
        pushTmul_smul_right]; simp
    rw [hsub]
    have hle : ‖pushTmul (evalHom B t) x (e j t - e k t)‖ ≤ ‖rsmul x (e j) - rsmul x (e k)‖ := by
      have hsq : ‖pushTmul (evalHom B t) x (e j t - e k t)‖ ^ 2 ≤
          ‖rsmul x (e j) - rsmul x (e k)‖ ^ 2 := by
        rw [norm_sq_eq_norm_innerR_self (B := B), innerR_pushforward, pushInner_tmul,
          norm_sq_eq_norm_innerR_self (B := C(unitInterval, B))]
        have hval : innerR C(unitInterval, B) (rsmul x (e j) - rsmul x (e k))
            (rsmul x (e j) - rsmul x (e k)) t =
            star (e j t - e k t) * innerR C(unitInterval, B) x x t * (e j t - e k t) := by
          rw [← rsmul_sub_right, innerR_rsmul_left, innerR_rsmul_right]
          change star (e j t - e k t) * (innerR C(unitInterval, B) x x t * (e j t - e k t)) = _
          rw [mul_assoc]
        change ‖star (e j t - e k t) * innerR C(unitInterval, B) x x t * (e j t - e k t)‖ ≤ _
        rw [← hval]
        exact ContinuousMap.norm_coe_le_norm _ t
      nlinarith [norm_nonneg (pushTmul (evalHom B t) x (e j t - e k t)),
        norm_nonneg (rsmul x (e j) - rsmul x (e k))]
    exact hle.trans_lt (by simpa [dist_eq_norm] using hN j hj k hk)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  have hlim : fiberMapFun (B := B) t x = u := hu.limUnder_eq
  rwa [hlim]

private lemma pushInner_fiberMapFun_tmul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (t : unitInterval) (x z : E) (b : B) :
    pushInner (evalHom B t) (fiberMapFun (B := B) t x) (pushTmul (evalHom B t) z b) =
      innerR C(unitInterval, B) x z t * b := by
  let e := Classical.choose (exists_contractive_approx_unit (B := B) x)
  have he := Classical.choose_spec (exists_contractive_approx_unit (B := B) x)
  have h1 : Filter.Tendsto (fun k => pushInner (evalHom B t) (pushTmul (evalHom B t) x (e k t))
      (pushTmul (evalHom B t) z b)) Filter.atTop
      (nhds (pushInner (evalHom B t) (fiberMapFun (B := B) t x) (pushTmul (evalHom B t) z b))) :=
    ((continuous_pushInner (evalHom B t)).comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
      (tendsto_fiberMapFun (B := B) t x)
  have h2 : Filter.Tendsto (fun k => innerR C(unitInterval, B) (rsmul x (e k)) z t * b)
      Filter.atTop (nhds (innerR C(unitInterval, B) x z t * b)) :=
    (((continuous_eval_const t).comp
      (continuous_innerR.comp (continuous_id.prodMk continuous_const))).mul
        continuous_const).continuousAt.tendsto.comp he.2.2
  have heq : ∀ k, pushInner (evalHom B t) (pushTmul (evalHom B t) x (e k t))
      (pushTmul (evalHom B t) z b) =
      innerR C(unitInterval, B) (rsmul x (e k)) z t * b := fun k => by
    rw [pushInner_tmul, innerR_rsmul_left]; rfl
  exact tendsto_nhds_unique h1 (h2.congr fun k => (heq k).symm)

lemma pushforward_eq_zero_of_pushInner_tmul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (t : unitInterval) (u : Pushforward C(unitInterval, B) B E (evalHom B t))
    (hu : ∀ z b, pushInner (evalHom B t) u (pushTmul (evalHom B t) z b) = 0) : u = 0 := by
  have hall : ∀ v, pushInner (evalHom B t) u v = 0 :=
    pushforward_induction (P := fun v => pushInner (evalHom B t) u v = 0) (evalHom B t)
      (isClosed_eq ((continuous_pushInner (evalHom B t)).comp (continuous_const.prodMk continuous_id))
        continuous_const)
      (fun q => by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        induction w using TensorProduct.inductionOn with
        | add a₁ a₂ ih₁ ih₂ =>
          rw [Submodule.Quotient.mk_add, pushCoe_add, pushInner_add_right, ih₁, ih₂, add_zero]
        | tmul z b => exact hu z b)
  exact (innerR_self_eq_zero_iff (B := B) u).mp (hall u)

/-- Canonical fiber evaluation map `fiberMap E t : E →L[ℂ] Pushforward C(unitInterval, B) B E (evalHom B t)`. -/
noncomputable def fiberMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (t : unitInterval) :
    E →L[ℂ] Pushforward C(unitInterval, B) B E (evalHom B t) := by
  have hnorm_le : ∀ x : E, ‖fiberMapFun (B := B) t x‖ ≤ ‖x‖ := fun x => by
    let e := Classical.choose (exists_contractive_approx_unit (B := B) x)
    have he := Classical.choose_spec (exists_contractive_approx_unit (B := B) x)
    refine le_of_tendsto (tendsto_fiberMapFun (B := B) t x).norm (Filter.Eventually.of_forall fun k => ?_)
    have hsq : ‖pushTmul (evalHom B t) x (e k t)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_sq_eq_norm_innerR_self (B := B), innerR_pushforward, pushInner_tmul,
        norm_sq_eq_norm_innerR_self (B := C(unitInterval, B))]
      have hpos : (0 : B) ≤ innerR C(unitInterval, B) x x t :=
        ContinuousMap.le_def.mp (innerR_self_nonneg x) t
      have hnn : 0 ≤ star (e k t) * innerR C(unitInterval, B) x x t * e k t := by
        simpa only [mul_assoc] using star_left_conjugate_nonneg hpos (e k t)
      exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg (he.2.1 k t) hnn).trans
        (ContinuousMap.norm_coe_le_norm _ t)
    nlinarith [norm_nonneg (pushTmul (evalHom B t) x (e k t)), norm_nonneg x]
  refine LinearMap.mkContinuous
    { toFun := fiberMapFun (B := B) t
      map_add' := fun x y => sub_eq_zero.mp (pushforward_eq_zero_of_pushInner_tmul t _ fun z b => by
        rw [show fiberMapFun (B := B) t (x + y) - (fiberMapFun (B := B) t x + fiberMapFun (B := B) t y) =
            fiberMapFun (B := B) t (x + y) + (-1 : ℂ) • fiberMapFun (B := B) t x +
              (-1 : ℂ) • fiberMapFun (B := B) t y by
            simp [sub_eq_add_neg]; abel,
          pushInner_add_left, pushInner_add_left, pushInner_smul_left, pushInner_smul_left,
          pushInner_fiberMapFun_tmul, pushInner_fiberMapFun_tmul, pushInner_fiberMapFun_tmul,
          innerR_add_left]
        simp [add_mul])
      map_smul' := fun c x => sub_eq_zero.mp (pushforward_eq_zero_of_pushInner_tmul t _ fun z b => by
        rw [RingHom.id_apply, show fiberMapFun (B := B) t (c • x) - c • fiberMapFun (B := B) t x =
            fiberMapFun (B := B) t (c • x) + (-1 : ℂ) • (c • fiberMapFun (B := B) t x) by
            simp [sub_eq_add_neg],
          pushInner_add_left, pushInner_smul_left, pushInner_smul_left,
          pushInner_fiberMapFun_tmul, pushInner_fiberMapFun_tmul, innerR_smul_left]
        simp [smul_mul_assoc]) }
    1 (fun x => by rw [one_mul]; exact hnorm_le x)

/-- Characterizing identity of `fiberMap`: `fiberMap t (rsmul x f) = pushTmul (evalHom t) x (f t)`. -/
lemma fiberMap_rsmul_eq_tmul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (t : unitInterval) (x : E) (f : C(unitInterval, B)) :
    fiberMap (B := B) t (rsmul x f) = pushTmul (evalHom B t) x (f t) :=
  sub_eq_zero.mp (pushforward_eq_zero_of_pushInner_tmul t _ fun z b => by
    have hdef : fiberMap (B := B) t (rsmul x f) = fiberMapFun (B := B) t (rsmul x f) := rfl
    rw [hdef, show fiberMapFun (B := B) t (rsmul x f) - pushTmul (evalHom B t) x (f t) =
        fiberMapFun (B := B) t (rsmul x f) + (-1 : ℂ) • pushTmul (evalHom B t) x (f t) by
          simp [sub_eq_add_neg],
      pushInner_add_left, pushInner_smul_left, pushInner_fiberMapFun_tmul, pushInner_tmul,
      innerR_rsmul_left]
    simp [mul_assoc])

lemma innerR_fiberMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (t : unitInterval) (x y : E) :
    innerR B (fiberMap (B := B) t x) (fiberMap (B := B) t y) =
      innerR C(unitInterval, B) x y t := by
  let ex := Classical.choose (exists_contractive_approx_unit (B := B) x)
  let ey := Classical.choose (exists_contractive_approx_unit (B := B) y)
  have hx : Filter.Tendsto (fun k => rsmul x (ex k)) Filter.atTop (nhds x) :=
    (Classical.choose_spec (exists_contractive_approx_unit (B := B) x)).2.2
  have hy : Filter.Tendsto (fun k => rsmul y (ey k)) Filter.atTop (nhds y) :=
    (Classical.choose_spec (exists_contractive_approx_unit (B := B) y)).2.2
  have h1 : Filter.Tendsto (fun k => innerR B (fiberMap (B := B) t (rsmul x (ex k)))
      (fiberMap (B := B) t (rsmul y (ey k)))) Filter.atTop
      (nhds (innerR B (fiberMap (B := B) t x) (fiberMap (B := B) t y))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hx_bd : ∀ k, ‖rsmul x (ex k)‖ ≤ ‖x‖ := fun k => by
      have hk := (Classical.choose_spec (exists_contractive_approx_unit (B := B) x)).2.1 k
      have hsq : ‖rsmul x (ex k)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [norm_sq_eq_norm_innerR_self (B := C(unitInterval, B)),
          norm_sq_eq_norm_innerR_self (B := C(unitInterval, B))]
        refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => ?_
        have hpos : (0 : B) ≤ innerR C(unitInterval, B) x x s :=
          ContinuousMap.le_def.mp (innerR_self_nonneg (B := C(unitInterval, B)) x) s
        have hnn : 0 ≤ star (ex k s) * innerR C(unitInterval, B) x x s * ex k s := by
          simpa only [mul_assoc] using star_left_conjugate_nonneg hpos (ex k s)
        have hval : innerR C(unitInterval, B) (rsmul x (ex k)) (rsmul x (ex k)) s =
            star (ex k s) * innerR C(unitInterval, B) x x s * ex k s := by
          rw [innerR_rsmul_left, innerR_rsmul_right]; change star (ex k s) * (_ * ex k s) = _; rw [mul_assoc]
        rw [hval]
        exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg (hk s) hnn).trans (ContinuousMap.norm_coe_le_norm _ s)
      nlinarith [norm_nonneg (rsmul x (ex k)), norm_nonneg x]
    have hdx := Metric.tendsto_atTop.mp hx (ε / (2 * (‖y‖ + 1))) (by positivity)
    have hdy := Metric.tendsto_atTop.mp hy (ε / (2 * (‖x‖ + 1))) (by positivity)
    obtain ⟨N₁, hN₁⟩ := hdx
    obtain ⟨N₂, hN₂⟩ := hdy
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have hkx : ‖rsmul x (ex k) - x‖ < ε / (2 * (‖y‖ + 1)) := by
      simpa [dist_eq_norm] using hN₁ k (le_trans (le_max_left _ _) hk)
    have hky : ‖rsmul y (ey k) - y‖ < ε / (2 * (‖x‖ + 1)) := by
      simpa [dist_eq_norm] using hN₂ k (le_trans (le_max_right _ _) hk)
    have hsplit : innerR B (fiberMap (B := B) t (rsmul x (ex k))) (fiberMap (B := B) t (rsmul y (ey k))) -
        innerR B (fiberMap (B := B) t x) (fiberMap (B := B) t y) =
        innerR B (fiberMap (B := B) t (rsmul x (ex k))) (fiberMap (B := B) t (rsmul y (ey k) - y)) +
          innerR B (fiberMap (B := B) t (rsmul x (ex k) - x)) (fiberMap (B := B) t y) := by
      rw [map_sub, map_sub, innerR_sub_right, innerR_sub_left]; abel
    have hbd_f : ∀ z : E, ‖fiberMap (B := B) t z‖ ≤ ‖z‖ := fun z => by
      have h := Classical.choose_spec (exists_contractive_approx_unit (B := B) z)
      have hlim := (tendsto_fiberMapFun (B := B) t z).norm
      refine le_of_tendsto hlim (Filter.Eventually.of_forall fun m => ?_)
      have hsq : ‖pushTmul (evalHom B t) z (Classical.choose (exists_contractive_approx_unit (B := B) z) m t)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [norm_sq_eq_norm_innerR_self (B := B), innerR_pushforward, pushInner_tmul,
          norm_sq_eq_norm_innerR_self (B := C(unitInterval, B))]
        have hpos : (0 : B) ≤ innerR C(unitInterval, B) z z t :=
          ContinuousMap.le_def.mp (innerR_self_nonneg (B := C(unitInterval, B)) z) t
        have hnn : 0 ≤ star (Classical.choose (exists_contractive_approx_unit (B := B) z) m t) *
            innerR C(unitInterval, B) z z t *
            Classical.choose (exists_contractive_approx_unit (B := B) z) m t := by
          simpa only [mul_assoc] using star_left_conjugate_nonneg hpos _
        exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg (h.2.1 m t) hnn).trans
          (ContinuousMap.norm_coe_le_norm _ t)
      nlinarith [norm_nonneg (pushTmul (evalHom B t) z (Classical.choose (exists_contractive_approx_unit (B := B) z) m t)),
        norm_nonneg z]
    have ht1 : ‖rsmul x (ex k)‖ * ‖rsmul y (ey k) - y‖ < ε / 2 :=
      calc ‖rsmul x (ex k)‖ * ‖rsmul y (ey k) - y‖
          ≤ (‖x‖ + 1) * ‖rsmul y (ey k) - y‖ := mul_le_mul_of_nonneg_right (by linarith [hx_bd k]) (norm_nonneg _)
        _ < (‖x‖ + 1) * (ε / (2 * (‖x‖ + 1))) := mul_lt_mul_of_pos_left hky (by positivity)
        _ = ε / 2 := by field_simp [show (‖x‖ + 1) ≠ 0 by positivity]
    have ht2 : ‖rsmul x (ex k) - x‖ * ‖y‖ < ε / 2 :=
      calc ‖rsmul x (ex k) - x‖ * ‖y‖
          ≤ ‖rsmul x (ex k) - x‖ * (‖y‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (2 * (‖y‖ + 1))) * (‖y‖ + 1) := mul_lt_mul_of_pos_right hkx (by positivity)
        _ = ε / 2 := by field_simp [show (‖y‖ + 1) ≠ 0 by positivity]
    rw [hsplit]
    calc ‖innerR B (fiberMap (B := B) t (rsmul x (ex k))) (fiberMap (B := B) t (rsmul y (ey k) - y)) +
            innerR B (fiberMap (B := B) t (rsmul x (ex k) - x)) (fiberMap (B := B) t y)‖
        ≤ ‖innerR B (fiberMap (B := B) t (rsmul x (ex k))) (fiberMap (B := B) t (rsmul y (ey k) - y))‖ +
            ‖innerR B (fiberMap (B := B) t (rsmul x (ex k) - x)) (fiberMap (B := B) t y)‖ := norm_add_le _ _
      _ ≤ ‖fiberMap (B := B) t (rsmul x (ex k))‖ * ‖fiberMap (B := B) t (rsmul y (ey k) - y)‖ +
            ‖fiberMap (B := B) t (rsmul x (ex k) - x)‖ * ‖fiberMap (B := B) t y‖ :=
          add_le_add (norm_innerR_le _ _) (norm_innerR_le _ _)
      _ ≤ ‖rsmul x (ex k)‖ * ‖rsmul y (ey k) - y‖ + ‖rsmul x (ex k) - x‖ * ‖y‖ :=
          add_le_add
            (mul_le_mul (hbd_f _) (hbd_f _) (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul (hbd_f _) (hbd_f _) (norm_nonneg _) (norm_nonneg _))
      _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
      _ = ε := add_halves ε
  have h2 : Filter.Tendsto (fun k => innerR C(unitInterval, B) (rsmul x (ex k)) (rsmul y (ey k)) t)
      Filter.atTop (nhds (innerR C(unitInterval, B) x y t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hx_bd : ∀ k, ‖rsmul x (ex k)‖ ≤ ‖x‖ := fun k => by
      have hk := (Classical.choose_spec (exists_contractive_approx_unit (B := B) x)).2.1 k
      have hsq : ‖rsmul x (ex k)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [norm_sq_eq_norm_innerR_self (B := C(unitInterval, B)),
          norm_sq_eq_norm_innerR_self (B := C(unitInterval, B))]
        refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => ?_
        have hpos : (0 : B) ≤ innerR C(unitInterval, B) x x s :=
          ContinuousMap.le_def.mp (innerR_self_nonneg (B := C(unitInterval, B)) x) s
        have hnn : 0 ≤ star (ex k s) * innerR C(unitInterval, B) x x s * ex k s := by
          simpa only [mul_assoc] using star_left_conjugate_nonneg hpos (ex k s)
        have hval : innerR C(unitInterval, B) (rsmul x (ex k)) (rsmul x (ex k)) s =
            star (ex k s) * innerR C(unitInterval, B) x x s * ex k s := by
          rw [innerR_rsmul_left, innerR_rsmul_right]; change star (ex k s) * (_ * ex k s) = _; rw [mul_assoc]
        rw [hval]
        exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg (hk s) hnn).trans (ContinuousMap.norm_coe_le_norm _ s)
      nlinarith [norm_nonneg (rsmul x (ex k)), norm_nonneg x]
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx (ε / (2 * (‖y‖ + 1))) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hy (ε / (2 * (‖x‖ + 1))) (by positivity)
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have hkx : ‖rsmul x (ex k) - x‖ < ε / (2 * (‖y‖ + 1)) := by
      simpa [dist_eq_norm] using hN₁ k (le_trans (le_max_left _ _) hk)
    have hky : ‖rsmul y (ey k) - y‖ < ε / (2 * (‖x‖ + 1)) := by
      simpa [dist_eq_norm] using hN₂ k (le_trans (le_max_right _ _) hk)
    have heq : innerR C(unitInterval, B) (rsmul x (ex k)) (rsmul y (ey k)) t -
        innerR C(unitInterval, B) x y t =
        innerR C(unitInterval, B) (rsmul x (ex k)) (rsmul y (ey k) - y) t +
          innerR C(unitInterval, B) (rsmul x (ex k) - x) y t := by
      rw [innerR_sub_right, innerR_sub_left]; simp only [ContinuousMap.sub_apply]; abel
    rw [heq]
    have ht1 : ‖rsmul x (ex k)‖ * ‖rsmul y (ey k) - y‖ < ε / 2 :=
      calc ‖rsmul x (ex k)‖ * ‖rsmul y (ey k) - y‖
          ≤ (‖x‖ + 1) * ‖rsmul y (ey k) - y‖ := mul_le_mul_of_nonneg_right (by linarith [hx_bd k]) (norm_nonneg _)
        _ < (‖x‖ + 1) * (ε / (2 * (‖x‖ + 1))) := mul_lt_mul_of_pos_left hky (by positivity)
        _ = ε / 2 := by field_simp [show (‖x‖ + 1) ≠ 0 by positivity]
    have ht2 : ‖rsmul x (ex k) - x‖ * ‖y‖ < ε / 2 :=
      calc ‖rsmul x (ex k) - x‖ * ‖y‖
          ≤ ‖rsmul x (ex k) - x‖ * (‖y‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (2 * (‖y‖ + 1))) * (‖y‖ + 1) := mul_lt_mul_of_pos_right hkx (by positivity)
        _ = ε / 2 := by field_simp [show (‖y‖ + 1) ≠ 0 by positivity]
    calc ‖innerR C(unitInterval, B) (rsmul x (ex k)) (rsmul y (ey k) - y) t +
            innerR C(unitInterval, B) (rsmul x (ex k) - x) y t‖
        ≤ ‖innerR C(unitInterval, B) (rsmul x (ex k)) (rsmul y (ey k) - y) t‖ +
            ‖innerR C(unitInterval, B) (rsmul x (ex k) - x) y t‖ := norm_add_le _ _
      _ ≤ ‖innerR C(unitInterval, B) (rsmul x (ex k)) (rsmul y (ey k) - y)‖ +
            ‖innerR C(unitInterval, B) (rsmul x (ex k) - x) y‖ :=
          add_le_add (ContinuousMap.norm_coe_le_norm _ t) (ContinuousMap.norm_coe_le_norm _ t)
      _ ≤ ‖rsmul x (ex k)‖ * ‖rsmul y (ey k) - y‖ + ‖rsmul x (ex k) - x‖ * ‖y‖ :=
          add_le_add (norm_innerR_le _ _) (norm_innerR_le _ _)
      _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
      _ = ε := add_halves ε
  exact tendsto_nhds_unique h1 (h2.congr fun k => by
    rw [fiberMap_rsmul_eq_tmul, fiberMap_rsmul_eq_tmul, innerR_pushforward, pushInner_tmul,
      innerR_rsmul_left, innerR_rsmul_right]
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, evalHom_apply, mul_assoc])

lemma norm_fiberMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (t : unitInterval) (x : E) :
    ‖fiberMap (B := B) t x‖ = √‖innerR C(unitInterval, B) x x t‖ := by
  rw [norm_eq_sqrt_norm_innerR_self (B := B), innerR_fiberMap]

lemma norm_fiberMap_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (t : unitInterval) (x : E) :
    ‖fiberMap (B := B) t x‖ ≤ ‖x‖ := by
  rw [norm_fiberMap]
  conv_rhs => rw [norm_eq_sqrt_norm_innerR_self (B := C(unitInterval, B))]
  exact Real.sqrt_le_sqrt (ContinuousMap.norm_coe_le_norm _ t)

lemma pushTmul_eval_eq_rsmul_fiberMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (t : unitInterval) (x : E) (b : B) :
    pushTmul (evalHom B t) x b = rsmul (fiberMap (B := B) t x) b := by
  have he := Classical.choose_spec (exists_contractive_approx_unit (B := B) x)
  let e := Classical.choose (exists_contractive_approx_unit (B := B) x)
  have h1 : Filter.Tendsto (fun k => pushTmul (evalHom B t) (rsmul x (e k)) b) Filter.atTop
      (nhds (pushTmul (evalHom B t) x b)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp he.2.2 (ε / (‖b‖ + 1)) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm, show pushTmul (evalHom B t) (rsmul x (e k)) b - pushTmul (evalHom B t) x b =
        pushTmul (evalHom B t) (rsmul x (e k) - x) b by
      rw [sub_eq_add_neg, sub_eq_add_neg, pushTmul_add_left,
        show -x = (-1 : ℂ) • x by simp, pushTmul_smul_left]; simp]
    calc ‖pushTmul (evalHom B t) (rsmul x (e k) - x) b‖
        ≤ ‖rsmul x (e k) - x‖ * ‖b‖ := norm_pushTmul_le (evalHom B t) _ _
      _ < (ε / (‖b‖ + 1)) * (‖b‖ + 1) := by
          have hk' : ‖rsmul x (e k) - x‖ < ε / (‖b‖ + 1) := by simpa [dist_eq_norm] using hN k hk
          nlinarith [norm_nonneg b, norm_nonneg (rsmul x (e k) - x)]
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have h2 : Filter.Tendsto (fun k => rsmul (fiberMap (B := B) t (rsmul x (e k))) b) Filter.atTop
      (nhds (rsmul (fiberMap (B := B) t x) b)) := by
    have hcont : Continuous (fun v : Pushforward C(unitInterval, B) B E (evalHom B t) => rsmul v b) :=
      continuous_pushRsmul (evalHom B t) b
    exact (hcont.comp (fiberMap (B := B) t).continuous).continuousAt.tendsto.comp he.2.2
  refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
  rw [fiberMap_rsmul_eq_tmul, pushTmul_rsmul_eq]
  exact pushRsmul_tmul (evalHom B t) x (e k t) b

lemma pushforwardOp_eval_rankOne {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (t : unitInterval) (x y : E) :
    pushforwardOp (evalHom B t) (rankOne (B := C(unitInterval, B)) x y) =
      rankOne (B := B) (fiberMap (B := B) t x) (fiberMap (B := B) t y) := by
  refine pushforwardOp_ext (evalHom B t) fun z b => ?_
  rw [pushforwardOp_tmul]
  change pushTmul (evalHom B t) (rsmul x (innerR C(unitInterval, B) y z)) b =
    rsmul (fiberMap (B := B) t x) (innerR B (fiberMap (B := B) t y) (pushTmul (evalHom B t) z b))
  rw [pushTmul_rsmul_eq, pushTmul_eval_eq_rsmul_fiberMap, pushTmul_eval_eq_rsmul_fiberMap,
    innerR_rsmul_right, innerR_fiberMap]
  rfl

lemma fiberMap_rsmul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (t : unitInterval) (x : E) (f : C(unitInterval, B)) :
    fiberMap (B := B) t (rsmul x f) = rsmul (fiberMap (B := B) t x) (f t) := by
  refine sub_eq_zero.mp ((innerR_self_eq_zero_iff (B := B) _).mp ?_)
  simp only [innerR_sub_left, innerR_sub_right, innerR_rsmul_left, innerR_rsmul_right,
    innerR_fiberMap]
  simp [mul_assoc]

lemma fiberMap_op {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul C(unitInterval, B)ᵐᵒᵖ F]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ F] [CompleteSpace F]
    (t : unitInterval) (T : Adjointable C(unitInterval, B) E F) (x : E) :
    fiberMap (B := B) t (T x) = pushforwardOp (evalHom B t) T (fiberMap (B := B) t x) := by
  have hx := (Classical.choose_spec (exists_contractive_approx_unit (B := B) x)).2.2
  let ex := Classical.choose (exists_contractive_approx_unit (B := B) x)
  have hTcont : Continuous (T : E → F) :=
    AddMonoidHomClass.continuous_of_bound T.toLinearMap.toAddMonoidHom ‖T‖ (Adjointable.opNorm_apply_le T)
  have hPTcont : Continuous (pushforwardOp (evalHom B t) T :
      Pushforward C(unitInterval, B) B E (evalHom B t) →
        Pushforward C(unitInterval, B) B F (evalHom B t)) :=
    AddMonoidHomClass.continuous_of_bound (pushforwardOp (evalHom B t) T).toLinearMap.toAddMonoidHom
      ‖pushforwardOp (evalHom B t) T‖ (Adjointable.opNorm_apply_le (pushforwardOp (evalHom B t) T))
  have h1 : Filter.Tendsto (fun k => fiberMap (B := B) t (T (rsmul x (ex k)))) Filter.atTop
      (nhds (fiberMap (B := B) t (T x))) :=
    ((fiberMap (B := B) t).continuous.comp hTcont).continuousAt.tendsto.comp hx
  have h2 : Filter.Tendsto (fun k => pushforwardOp (evalHom B t) T
      (fiberMap (B := B) t (rsmul x (ex k)))) Filter.atTop
      (nhds (pushforwardOp (evalHom B t) T (fiberMap (B := B) t x))) :=
    (hPTcont.comp (fiberMap (B := B) t).continuous).continuousAt.tendsto.comp hx
  exact tendsto_nhds_unique h1 (h2.congr fun k => by
    rw [T.map_rsmul, fiberMap_rsmul_eq_tmul, fiberMap_rsmul_eq_tmul, pushforwardOp_tmul])

/-- Surjectivity of `fiberMap E t : E → Pushforward C(unitInterval, B) B E (evalHom B t)`
(via completeness of the Banach quotient `E ⧸ fiberNull t`). -/
theorem fiberMap_surjective {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    (t : unitInterval) :
    Function.Surjective (fiberMap (B := B) (E := E) t) := by
  let N := fiberNull (B := B) (E := E) t
  have : IsClosed (N : Set E) := by
    change IsClosed { x : E | innerR C(unitInterval, B) x x t = 0 }
    exact isClosed_eq ((continuous_eval_const t).comp
      (continuous_innerR.comp (continuous_id.prodMk continuous_id))) continuous_const
  let fq : (E ⧸ N) →ₗ[ℂ] Pushforward C(unitInterval, B) B E (evalHom B t) :=
    N.liftQ (fiberMap (B := B) t).toLinearMap fun x hx => by
      change fiberMap (B := B) t x = 0
      exact norm_eq_zero.mp (by rw [norm_fiberMap, show innerR C(unitInterval, B) x x t = 0 from hx,
        norm_zero, Real.sqrt_zero])
  have hnorm_q : ∀ q : E ⧸ N, ‖fq q‖ = ‖q‖ := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    change ‖fiberMap (B := B) t x‖ = ‖(Submodule.Quotient.mk x : E ⧸ N)‖
    rw [norm_fiberMap]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨y, hy_eq, hy_lt⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk x : E ⧸ N) hε
      have hmem : y - x ∈ N := (Submodule.Quotient.eq N).mp hy_eq
      have h0 : fiberMap (B := B) t (y - x) = 0 :=
        norm_eq_zero.mp (by rw [norm_fiberMap, show innerR C(unitInterval, B) (y - x) (y - x) t = 0 from hmem,
          norm_zero, Real.sqrt_zero])
      rw [← norm_fiberMap, show fiberMap (B := B) t x = fiberMap (B := B) t y by
        exact (sub_eq_zero.mp (by rw [← map_sub, h0])).symm]
      exact (norm_fiberMap_le (B := B) t y).trans hy_lt.le
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨y, hy, hbd⟩ := norm_fiber_quot_approx (B := B) x t (ε := ε ^ 2) (by positivity)
      calc ‖(Submodule.Quotient.mk x : E ⧸ N)‖
          = ‖(Submodule.Quotient.mk (x - y) : E ⧸ N)‖ := by
            congr 1; exact (Submodule.Quotient.eq N).mpr (by simpa using hy)
        _ ≤ ‖x - y‖ := Submodule.Quotient.norm_mk_le N (x - y)
        _ ≤ √(‖innerR C(unitInterval, B) x x t‖ + ε ^ 2) := hbd
        _ ≤ √‖innerR C(unitInterval, B) x x t‖ + ε := by
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            nlinarith [Real.sqrt_nonneg ‖innerR C(unitInterval, B) x x t‖,
              Real.sq_sqrt (norm_nonneg (innerR C(unitInterval, B) x x t))]
  have hisom : Isometry fq := AddMonoidHomClass.isometry_of_norm fq hnorm_q
  have hclosed : IsClosed (Set.range fq) := hisom.isClosedEmbedding.isClosed_range
  have hrange_eq : Set.range fq = Set.range (fiberMap (B := B) (E := E) t) := by
    ext u; constructor
    · rintro ⟨q, rfl⟩; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hdense : Dense (Set.range (fiberMap (B := B) (E := E) t)) := by
    have hsub : (Submodule.span ℂ { u : Pushforward C(unitInterval, B) B E (evalHom B t) |
        ∃ (x : E) (b : B), u = pushTmul (evalHom B t) x b } : Set _) ⊆
        Set.range (fiberMap (B := B) (E := E) t) := by
      let R : Submodule ℂ (Pushforward C(unitInterval, B) B E (evalHom B t)) :=
        (fiberMap (B := B) t).toLinearMap.range
      change (Submodule.span ℂ { u : Pushforward C(unitInterval, B) B E (evalHom B t) |
        ∃ (x : E) (b : B), u = pushTmul (evalHom B t) x b } : Set _) ⊆ R.carrier
      intro u hu
      exact Submodule.span_induction (p := fun u _ => u ∈ R)
        (by rintro _ ⟨x, b, rfl⟩
            exact ⟨rsmul x (constHom B b), fiberMap_rsmul_eq_tmul t x (constHom B b)⟩)
        R.zero_mem (fun a b _ _ ha hb => R.add_mem ha hb) (fun c a _ ha => R.smul_mem c ha) hu
    intro u
    exact closure_mono hsub (dense_span_pushTmul (evalHom B t) u)
  rw [← Set.range_eq_univ, ← hrange_eq, ← hclosed.closure_eq, hrange_eq, hdense.closure_eq]

/-- Gluing of two complete Hilbert `C(unitInterval, B)`-modules `E₁, E₂` along a unitary
`U : Fiber(E₁, 1) ≃_u Fiber(E₂, 0)`. -/
structure Glue {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul C(unitInterval, B)ᵐᵒᵖ E₁]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul C(unitInterval, B)ᵐᵒᵖ E₂]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E₂] [CompleteSpace E₂]
    (U : AdjointableEquiv B
      (Pushforward C(unitInterval, B) B E₁ (evalHom B 1))
      (Pushforward C(unitInterval, B) B E₂ (evalHom B 0))) where
  fst : E₁
  snd : E₂
  compat : U (fiberMap (B := B) 1 fst) = fiberMap (B := B) 0 snd

namespace Glue

variable {E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul C(unitInterval, B)ᵐᵒᵖ E₁]
variable [CStarModule C(unitInterval, B)ᵐᵒᵖ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul C(unitInterval, B)ᵐᵒᵖ E₂]
variable [CStarModule C(unitInterval, B)ᵐᵒᵖ E₂] [CompleteSpace E₂]
variable {U : AdjointableEquiv B
  (Pushforward C(unitInterval, B) B E₁ (evalHom B 1))
  (Pushforward C(unitInterval, B) B E₂ (evalHom B 0))}

/-- Left half reparametrization `s ↦ f(s / 2)` on `unitInterval`. -/
noncomputable def leftHalf (f : C(unitInterval, B)) : C(unitInterval, B) :=
  ⟨fun s => f ⟨s.val / 2, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩,
    f.continuous.comp ((continuous_subtype_val.div_const 2).subtype_mk _)⟩

/-- Right half reparametrization `s ↦ f((1 + s) / 2)` on `unitInterval`. -/
noncomputable def rightHalf (f : C(unitInterval, B)) : C(unitInterval, B) :=
  ⟨fun s => f ⟨(1 + s.val) / 2, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩,
    f.continuous.comp (((continuous_const.add continuous_subtype_val).div_const 2).subtype_mk _)⟩

omit [PartialOrder B] [StarOrderedRing B] in
lemma leftHalf_one_eq_rightHalf_zero (f : C(unitInterval, B)) :
    leftHalf f 1 = rightHalf f 0 := by
  change f ⟨1 / 2, _⟩ = f ⟨(1 + 0) / 2, _⟩
  congr 1; apply Subtype.ext; ring

/-- Clamped left reparametrization `s ↦ min 1 (max 0 (2s))` on `unitInterval`. -/
def clampLeft (s : unitInterval) : unitInterval :=
  ⟨min 1 (max 0 (2 * s.val)), Set.mem_Icc.mpr ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩

/-- Clamped right reparametrization `s ↦ min 1 (max 0 (2s - 1))` on `unitInterval`. -/
def clampRight (s : unitInterval) : unitInterval :=
  ⟨min 1 (max 0 (2 * s.val - 1)), Set.mem_Icc.mpr ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩

lemma clampLeft_val_of_le {s : unitInterval} (hs : s.val ≤ 1 / 2) :
    (clampLeft s).val = 2 * s.val := by
  change min 1 (max 0 (2 * s.val)) = 2 * s.val
  simp [max_eq_right (show 0 ≤ 2 * s.val by linarith [s.2.1]),
    min_eq_right (show 2 * s.val ≤ 1 by linarith)]

lemma clampRight_val_of_ge {s : unitInterval} (hs : 1 / 2 ≤ s.val) :
    (clampRight s).val = 2 * s.val - 1 := by
  change min 1 (max 0 (2 * s.val - 1)) = 2 * s.val - 1
  simp [max_eq_right (show 0 ≤ 2 * s.val - 1 by linarith),
    min_eq_right (show 2 * s.val - 1 ≤ 1 by linarith [s.2.2])]

private lemma clampLeft_div_two (t : unitInterval) :
    clampLeft ⟨t.val / 2, Set.mem_Icc.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ = t := by
  apply Subtype.ext
  rw [clampLeft_val_of_le (by linarith [t.2.2])]
  ring

private lemma clampRight_mid (t : unitInterval) :
    clampRight ⟨(1 + t.val) / 2, Set.mem_Icc.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ = t := by
  apply Subtype.ext
  rw [clampRight_val_of_ge (by linarith [t.2.1])]
  ring

/-- Glue two continuous functions `g₁, g₂ : C(unitInterval, B)` matching at `g₁ 1 = g₂ 0`. -/
noncomputable def glueCM (g₁ g₂ : C(unitInterval, B)) (h : g₁ 1 = g₂ 0) : C(unitInterval, B) :=
  ⟨fun s => if s.val ≤ 1 / 2 then g₁ (clampLeft s) else g₂ (clampRight s), by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    have hc1 : Continuous fun r : unitInterval => g₁ (clampLeft r) :=
      g₁.continuous.comp ((continuous_const.min (continuous_const.max
        (continuous_const.mul continuous_subtype_val))).subtype_mk _)
    have hc2 : Continuous fun r : unitInterval => g₂ (clampRight r) :=
      g₂.continuous.comp ((continuous_const.min (continuous_const.max
        ((continuous_const.mul continuous_subtype_val).sub continuous_const))).subtype_mk _)
    by_cases hs : s.val < 1 / 2
    · have hev : ∀ᶠ r in nhds s, r.val < 1 / 2 :=
        (isOpen_lt continuous_subtype_val continuous_const).mem_nhds hs
      exact hc1.continuousAt.congr (hev.mono fun r hr => (ite_eq_left hr.le).symm)
    · by_cases hs' : 1 / 2 < s.val
      · have hev : ∀ᶠ r in nhds s, 1 / 2 < r.val :=
          (isOpen_lt continuous_const continuous_subtype_val).mem_nhds hs'
        exact hc2.continuousAt.congr (hev.mono fun r hr => (ite_eq_right (not_le_of_gt hr)).symm)
      · have hseq : s.val = 1 / 2 := le_antisymm (not_lt.mp hs') (not_lt.mp hs)
        have hcl : clampLeft s = 1 := Subtype.ext (by rw [clampLeft_val_of_le hseq.le, hseq]; norm_num)
        have hcr : clampRight s = 0 := Subtype.ext (by rw [clampRight_val_of_ge hseq.ge, hseq]; norm_num)
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousAt_iff.mp (hc1.continuousAt (x := s)) ε hε
        obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousAt_iff.mp (hc2.continuousAt (x := s)) ε hε
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr => ?_⟩
        rw [ite_eq_left hseq.le]
        by_cases hrl : r.val ≤ 1 / 2
        · rw [ite_eq_left hrl]; exact hd₁ (hr.trans_le (min_le_left _ _))
        · rw [ite_eq_right hrl, hcl, h, ← hcr]; exact hd₂ (hr.trans_le (min_le_right _ _))⟩

omit [PartialOrder B] [StarOrderedRing B] in
lemma glueCM_apply (g₁ g₂ : C(unitInterval, B)) (h : g₁ 1 = g₂ 0) (s : unitInterval) :
    glueCM g₁ g₂ h s = if s.val ≤ 1 / 2 then g₁ (clampLeft s) else g₂ (clampRight s) := rfl

@[ext]
lemma ext {p q : Glue U} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  cases p; cases q; congr

instance : AddCommGroup (Glue U) where
  add p q := ⟨p.fst + q.fst, p.snd + q.snd, by
    rw [map_add, U.toAdjointable.map_add, p.compat, q.compat, map_add]⟩
  zero := ⟨0, 0, by simp [map_zero, U.toAdjointable.map_zero]⟩
  neg p := ⟨-p.fst, -p.snd, by
    rw [map_neg, U.toAdjointable.map_neg, p.compat, map_neg]⟩
  sub p q := ⟨p.fst - q.fst, p.snd - q.snd, by
    rw [map_sub, U.toAdjointable.map_sub, p.compat, q.compat, map_sub]⟩
  nsmul n p := ⟨n • p.fst, n • p.snd, by
    rw [map_nsmul, show U (n • fiberMap 1 p.fst) = n • U (fiberMap 1 p.fst) from
      U.toAdjointable.toLinearMap.toAddMonoidHom.map_nsmul _ _, p.compat, map_nsmul]⟩
  zsmul n p := ⟨n • p.fst, n • p.snd, by
    rw [map_zsmul, show U (n • fiberMap 1 p.fst) = n • U (fiberMap 1 p.fst) from
      U.toAdjointable.toLinearMap.toAddMonoidHom.map_zsmul _ _, p.compat, map_zsmul]⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)

instance : Module ℂ (Glue U) where
  smul c p := ⟨c • p.fst, c • p.snd, by
    rw [map_smul, U.toAdjointable.map_smul, p.compat, map_smul]⟩
  one_smul _ := ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _) (zero_smul _ _)

noncomputable instance : NormedAddCommGroup (Glue U) :=
  NormedAddCommGroup.induced (Glue U) (E₁ × E₂)
    (AddMonoidHom.mk' (fun p : Glue U => (p.fst, p.snd)) fun _ _ => rfl)
    (fun _ _ h => ext (congrArg Prod.fst h) (congrArg Prod.snd h))

instance : NormedSpace ℂ (Glue U) where
  norm_smul_le c p := norm_smul_le c (p.fst, p.snd)

instance : CompleteSpace (Glue U) := by
  let S : Set (E₁ × E₂) := { p | U (fiberMap (B := B) 1 p.1) = fiberMap (B := B) 0 p.2 }
  have hUcont : Continuous (U.toAdjointable :
      Pushforward C(unitInterval, B) B E₁ (evalHom B 1) →
        Pushforward C(unitInterval, B) B E₂ (evalHom B 0)) :=
    AddMonoidHomClass.continuous_of_bound U.toAdjointable.toLinearMap.toAddMonoidHom
      ‖U.toAdjointable‖ (Adjointable.opNorm_apply_le _)
  have hcl : IsClosed S := isClosed_eq
    (hUcont.comp ((fiberMap (B := B) 1).continuous.comp continuous_fst))
    ((fiberMap (B := B) 0).continuous.comp continuous_snd)
  let e : Glue U ≃ᵢ S :=
    { toFun := fun p => ⟨(p.fst, p.snd), p.compat⟩
      invFun := fun s => ⟨s.1.1, s.1.2, s.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      isometry_toFun := fun _ _ => rfl }
  have : CompleteSpace S := hcl.completeSpace_coe
  exact e.completeSpace_iff.mpr inferInstance

noncomputable instance : SMul C(unitInterval, B)ᵐᵒᵖ (Glue U) where
  smul b p := ⟨rsmul p.fst (leftHalf b.unop), rsmul p.snd (rightHalf b.unop), by
    rw [fiberMap_rsmul, fiberMap_rsmul, U.toAdjointable.map_rsmul, p.compat,
      leftHalf_one_eq_rightHalf_zero]⟩

noncomputable instance : Inner C(unitInterval, B)ᵐᵒᵖ (Glue U) where
  inner p q := MulOpposite.op (glueCM (innerR C(unitInterval, B) p.fst q.fst)
    (innerR C(unitInterval, B) p.snd q.snd) (by
      rw [← innerR_fiberMap 1, ← innerR_fiberMap 0, ← U.inner_map_map, p.compat, q.compat]))

noncomputable instance : CStarModule C(unitInterval, B)ᵐᵒᵖ (Glue U) where
  inner_add_right := fun {x y z} => congrArg MulOpposite.op (ContinuousMap.ext fun s => by
    change (if s.val ≤ 1 / 2 then innerR C(unitInterval, B) x.fst (y.fst + z.fst) (clampLeft s)
      else innerR C(unitInterval, B) x.snd (y.snd + z.snd) (clampRight s)) =
      (if s.val ≤ 1 / 2 then innerR C(unitInterval, B) x.fst y.fst (clampLeft s)
        else innerR C(unitInterval, B) x.snd y.snd (clampRight s)) +
      (if s.val ≤ 1 / 2 then innerR C(unitInterval, B) x.fst z.fst (clampLeft s)
        else innerR C(unitInterval, B) x.snd z.snd (clampRight s))
    split_ifs <;> simp [innerR_add_right])
  inner_self_nonneg := fun {x} => ContinuousMap.le_def.mpr fun s => by
    change (0 : B) ≤ if s.val ≤ 1 / 2
      then innerR C(unitInterval, B) x.fst x.fst (clampLeft s)
      else innerR C(unitInterval, B) x.snd x.snd (clampRight s)
    split_ifs
    · exact ContinuousMap.le_def.mp (innerR_self_nonneg (B := C(unitInterval, B)) x.fst) _
    · exact ContinuousMap.le_def.mp (innerR_self_nonneg (B := C(unitInterval, B)) x.snd) _
  inner_self := fun {x} => by
    constructor
    · intro h
      have h' : ∀ s, (if s.val ≤ 1 / 2
          then innerR C(unitInterval, B) x.fst x.fst (clampLeft s)
          else innerR C(unitInterval, B) x.snd x.snd (clampRight s)) = 0 :=
        fun s => congrFun (congrArg DFunLike.coe (congrArg MulOpposite.unop h)) s
      refine ext ((innerR_self_eq_zero_iff (B := C(unitInterval, B)) x.fst).mp (ContinuousMap.ext fun t => ?_))
        ((innerR_self_eq_zero_iff (B := C(unitInterval, B)) x.snd).mp (ContinuousMap.ext fun t => ?_))
      · have hs := h' ⟨t.val / 2, Set.mem_Icc.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩
        rw [ite_eq_left (by change t.val / 2 ≤ 1 / 2; linarith [t.2.2]), clampLeft_div_two] at hs
        exact hs
      · by_cases ht : t.val = 0
        · have ht0 : t = 0 := Subtype.ext ht
          rw [ht0, ← innerR_fiberMap 0, ← x.compat]
          change innerR B (U (fiberMap 1 x.fst)) (U (fiberMap 1 x.fst)) = 0
          rw [innerR_self_eq_zero_iff,
            show U (fiberMap 1 x.fst) = 0 by
              have h1 : innerR C(unitInterval, B) x.fst x.fst 1 = 0 := by
                have hs := h' ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
                rw [ite_eq_left (le_refl _),
                  show clampLeft ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩ = 1 from
                    Subtype.ext (by rw [clampLeft_val_of_le (le_refl _)]; norm_num)] at hs
                exact hs
              have : fiberMap (B := B) 1 x.fst = 0 :=
                norm_eq_zero.mp (by rw [norm_fiberMap, h1, norm_zero, Real.sqrt_zero])
              rw [this, U.toAdjointable.map_zero]]
        · have htpos : 0 < t.val := lt_of_le_of_ne t.2.1 (Ne.symm ht)
          have hs := h' ⟨(1 + t.val) / 2, Set.mem_Icc.mpr ⟨by linarith, by linarith [t.2.2]⟩⟩
          rw [ite_eq_right (by change ¬(1 + t.val) / 2 ≤ 1 / 2; linarith), clampRight_mid] at hs
          exact hs
    · rintro rfl
      refine congrArg MulOpposite.op (ContinuousMap.ext fun s => ?_)
      change (if s.val ≤ 1 / 2 then innerR C(unitInterval, B) (0 : E₁) 0 (clampLeft s)
        else innerR C(unitInterval, B) (0 : E₂) 0 (clampRight s)) = (0 : B)
      split_ifs <;> simp
  inner_op_smul_right := fun {a x y} => congrArg MulOpposite.op (ContinuousMap.ext fun s => by
    change (if s.val ≤ 1 / 2
        then innerR C(unitInterval, B) x.fst (rsmul y.fst (leftHalf a.unop)) (clampLeft s)
        else innerR C(unitInterval, B) x.snd (rsmul y.snd (rightHalf a.unop)) (clampRight s)) =
      (if s.val ≤ 1 / 2
        then innerR C(unitInterval, B) x.fst y.fst (clampLeft s)
        else innerR C(unitInterval, B) x.snd y.snd (clampRight s)) * a.unop s
    by_cases hs : s.val ≤ 1 / 2
    · rw [ite_eq_left hs, ite_eq_left hs, innerR_rsmul_right]
      change _ * a.unop ⟨(clampLeft s).val / 2, _⟩ = _ * a.unop s
      congr 2; apply Subtype.ext; change (clampLeft s).val / 2 = s.val
      rw [clampLeft_val_of_le hs]; ring
    · rw [ite_eq_right hs, ite_eq_right hs, innerR_rsmul_right]
      change _ * a.unop ⟨(1 + (clampRight s).val) / 2, _⟩ = _ * a.unop s
      congr 2; apply Subtype.ext; change (1 + (clampRight s).val) / 2 = s.val
      rw [clampRight_val_of_ge (le_of_not_ge hs)]; ring)
  inner_smul_right_complex := fun {z x y} => congrArg MulOpposite.op (ContinuousMap.ext fun s => by
    change (if s.val ≤ 1 / 2
        then innerR C(unitInterval, B) x.fst (z • y.fst) (clampLeft s)
        else innerR C(unitInterval, B) x.snd (z • y.snd) (clampRight s)) =
      z • (if s.val ≤ 1 / 2
        then innerR C(unitInterval, B) x.fst y.fst (clampLeft s)
        else innerR C(unitInterval, B) x.snd y.snd (clampRight s))
    by_cases hs : s.val ≤ 1 / 2 <;> simp [innerR_smul_right])
  star_inner := fun x y => congrArg MulOpposite.op (ContinuousMap.ext fun s => by
    change star (if s.val ≤ 1 / 2
        then innerR C(unitInterval, B) x.fst y.fst (clampLeft s)
        else innerR C(unitInterval, B) x.snd y.snd (clampRight s)) =
      (if s.val ≤ 1 / 2
        then innerR C(unitInterval, B) y.fst x.fst (clampLeft s)
        else innerR C(unitInterval, B) y.snd x.snd (clampRight s))
    split_ifs <;> exact congrFun (congrArg DFunLike.coe (star_innerR (B := C(unitInterval, B)) _ _)) _)
  norm_eq_sqrt_norm_inner_self := fun x => by
    have hsup : ‖glueCM (innerR C(unitInterval, B) x.fst x.fst)
        (innerR C(unitInterval, B) x.snd x.snd) (by
          rw [← innerR_fiberMap 1, ← innerR_fiberMap 0, ← U.inner_map_map, x.compat])‖ =
        max ‖innerR C(unitInterval, B) x.fst x.fst‖ ‖innerR C(unitInterval, B) x.snd x.snd‖ := by
      refine le_antisymm ?_ ?_
      · refine (ContinuousMap.norm_le _ (le_max_of_le_left (norm_nonneg _))).mpr fun s => ?_
        rw [glueCM_apply]
        split_ifs
        · exact (ContinuousMap.norm_coe_le_norm _ _).trans (le_max_left _ _)
        · exact (ContinuousMap.norm_coe_le_norm _ _).trans (le_max_right _ _)
      · refine max_le ?_ ?_
        · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
          have h := ContinuousMap.norm_coe_le_norm (glueCM (innerR C(unitInterval, B) x.fst x.fst)
            (innerR C(unitInterval, B) x.snd x.snd) (by
              rw [← innerR_fiberMap 1, ← innerR_fiberMap 0, ← U.inner_map_map, x.compat]))
            ⟨t.val / 2, Set.mem_Icc.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩
          rw [glueCM_apply, ite_eq_left (by change t.val / 2 ≤ 1 / 2; linarith [t.2.2]), clampLeft_div_two] at h
          exact h
        · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
          by_cases ht : t.val = 0
          · have ht0 : t = 0 := Subtype.ext ht
            have h0 : innerR C(unitInterval, B) x.snd x.snd 0 =
                innerR C(unitInterval, B) x.fst x.fst 1 := by
              rw [← innerR_fiberMap 0, ← x.compat, U.inner_map_map, innerR_fiberMap 1]
            conv_lhs => rw [ht0, h0]
            have h := ContinuousMap.norm_coe_le_norm (glueCM (innerR C(unitInterval, B) x.fst x.fst)
              (innerR C(unitInterval, B) x.snd x.snd) (by
                rw [← innerR_fiberMap 1, ← innerR_fiberMap 0, ← U.inner_map_map, x.compat]))
              ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
            rw [glueCM_apply, ite_eq_left (le_refl _),
              show clampLeft ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩ = 1 from
                Subtype.ext (by rw [clampLeft_val_of_le (le_refl _)]; norm_num)] at h
            exact h
          · have htpos : 0 < t.val := lt_of_le_of_ne t.2.1 (Ne.symm ht)
            have h := ContinuousMap.norm_coe_le_norm (glueCM (innerR C(unitInterval, B) x.fst x.fst)
              (innerR C(unitInterval, B) x.snd x.snd) (by
                rw [← innerR_fiberMap 1, ← innerR_fiberMap 0, ← U.inner_map_map, x.compat]))
              ⟨(1 + t.val) / 2, Set.mem_Icc.mpr ⟨by linarith, by linarith [t.2.2]⟩⟩
            rw [glueCM_apply, ite_eq_right (by change ¬(1 + t.val) / 2 ≤ 1 / 2; linarith), clampRight_mid] at h
            exact h
    rw [show inner C(unitInterval, B)ᵐᵒᵖ x x = MulOpposite.op (glueCM (innerR C(unitInterval, B) x.fst x.fst)
        (innerR C(unitInterval, B) x.snd x.snd) (by
          rw [← innerR_fiberMap 1, ← innerR_fiberMap 0, ← U.inner_map_map, x.compat])) from rfl,
      MulOpposite.norm_op]
    change max ‖x.fst‖ ‖x.snd‖ = √‖glueCM _ _ _‖
    rw [hsup, norm_eq_sqrt_norm_innerR_self (B := C(unitInterval, B)) x.fst,
      norm_eq_sqrt_norm_innerR_self (B := C(unitInterval, B)) x.snd,
      ← Monotone.map_max (fun _ _ => Real.sqrt_le_sqrt)]

/-- Induced adjointable operator `glueOp T₁ T₂` on glued modules when `V ∘ (T₁)_1 = (T₂)_0 ∘ U`. -/
noncomputable def glueOp {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul C(unitInterval, B)ᵐᵒᵖ F₁]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul C(unitInterval, B)ᵐᵒᵖ F₂]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ F₂] [CompleteSpace F₂]
    {V : AdjointableEquiv B
      (Pushforward C(unitInterval, B) B F₁ (evalHom B 1))
      (Pushforward C(unitInterval, B) B F₂ (evalHom B 0))}
    (T₁ : Adjointable C(unitInterval, B) E₁ F₁)
    (T₂ : Adjointable C(unitInterval, B) E₂ F₂)
    (hcompat : ∀ u, V (pushforwardOp (evalHom B 1) T₁ u) =
      pushforwardOp (evalHom B 0) T₂ (U u)) :
    Adjointable C(unitInterval, B) (Glue U) (Glue V) where
  toFun p := ⟨T₁ p.fst, T₂ p.snd, by
    rw [fiberMap_op, fiberMap_op, hcompat, p.compat]⟩
  adjointFun q := ⟨T₁.adj q.fst, T₂.adj q.snd, by
    rw [fiberMap_op, fiberMap_op]
    have hadj : ∀ v, U (pushforwardOp (evalHom B 1) T₁.adj v) =
        pushforwardOp (evalHom B 0) T₂.adj (V v) := fun v =>
      eq_of_forall_innerR_eq B fun w => by
        calc innerR B (U (pushforwardOp (evalHom B 1) T₁.adj v)) w
            = innerR B (pushforwardOp (evalHom B 1) T₁.adj v) (U.symm w) := by
                rw [← U.inner_map_map, U.right_inv]
          _ = innerR B v (pushforwardOp (evalHom B 1) T₁ (U.symm w)) := by
                rw [pushforwardOp_adj, (pushforwardOp (evalHom B 1) T₁).inner_map_right]; rfl
          _ = innerR B (V v) (V (pushforwardOp (evalHom B 1) T₁ (U.symm w))) := by
                rw [V.inner_map_map]
          _ = innerR B (V v) (pushforwardOp (evalHom B 0) T₂ (U (U.symm w))) := by
                rw [hcompat]
          _ = innerR B (pushforwardOp (evalHom B 0) T₂.adj (V v)) w := by
                rw [U.right_inv, pushforwardOp_adj, (pushforwardOp (evalHom B 0) T₂).inner_map_right]; rfl
    rw [hadj, q.compat]⟩
  inner_map_left p q := ContinuousMap.ext fun s => by
    change glueCM (innerR C(unitInterval, B) (T₁ p.fst) q.fst)
        (innerR C(unitInterval, B) (T₂ p.snd) q.snd)
        (by rw [← innerR_fiberMap 1, ← innerR_fiberMap 0, ← V.inner_map_map,
          fiberMap_op, fiberMap_op, hcompat, p.compat, q.compat]) s =
      glueCM (innerR C(unitInterval, B) p.fst (T₁.adj q.fst))
        (innerR C(unitInterval, B) p.snd (T₂.adj q.snd))
        (by
          change innerR C(unitInterval, B) p.fst (T₁.adjointFun q.fst) 1 =
            innerR C(unitInterval, B) p.snd (T₂.adjointFun q.snd) 0
          rw [← T₁.inner_map_left, ← T₂.inner_map_left,
            ← innerR_fiberMap 1, ← innerR_fiberMap 0, ← V.inner_map_map,
            fiberMap_op, fiberMap_op, hcompat, p.compat, q.compat]) s
    by_cases hs : s.val ≤ 1 / 2
    · rw [glueCM_apply, glueCM_apply, ite_eq_left hs, ite_eq_left hs]
      exact congrFun (congrArg DFunLike.coe (T₁.inner_map_left p.fst q.fst)) (clampLeft s)
    · rw [glueCM_apply, glueCM_apply, ite_eq_right hs, ite_eq_right hs]
      exact congrFun (congrArg DFunLike.coe (T₂.inner_map_left p.snd q.snd)) (clampRight s)

@[simp]
lemma glueOp_fst {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul C(unitInterval, B)ᵐᵒᵖ F₁]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul C(unitInterval, B)ᵐᵒᵖ F₂]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ F₂] [CompleteSpace F₂]
    {V : AdjointableEquiv B
      (Pushforward C(unitInterval, B) B F₁ (evalHom B 1))
      (Pushforward C(unitInterval, B) B F₂ (evalHom B 0))}
    (T₁ : Adjointable C(unitInterval, B) E₁ F₁) (T₂ : Adjointable C(unitInterval, B) E₂ F₂)
    (hcompat : ∀ u, V (pushforwardOp (evalHom B 1) T₁ u) =
      pushforwardOp (evalHom B 0) T₂ (U u)) (p : Glue U) :
    (glueOp T₁ T₂ hcompat p).fst = T₁ p.fst := rfl

@[simp]
lemma glueOp_snd {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul C(unitInterval, B)ᵐᵒᵖ F₁]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul C(unitInterval, B)ᵐᵒᵖ F₂]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ F₂] [CompleteSpace F₂]
    {V : AdjointableEquiv B
      (Pushforward C(unitInterval, B) B F₁ (evalHom B 1))
      (Pushforward C(unitInterval, B) B F₂ (evalHom B 0))}
    (T₁ : Adjointable C(unitInterval, B) E₁ F₁) (T₂ : Adjointable C(unitInterval, B) E₂ F₂)
    (hcompat : ∀ u, V (pushforwardOp (evalHom B 1) T₁ u) =
      pushforwardOp (evalHom B 0) T₂ (U u)) (p : Glue U) :
    (glueOp T₁ T₂ hcompat p).snd = T₂ p.snd := rfl

/-- Countable generation is preserved by gluing along any unitary equivalence. -/
lemma countablyGenerated_glue (h₁ : CountablyGenerated C(unitInterval, B) E₁)
    (h₂ : CountablyGenerated C(unitInterval, B) E₂) :
    CountablyGenerated C(unitInterval, B) (Glue U) := by
  obtain ⟨g₁, hg₁⟩ := h₁
  obtain ⟨g₂, hg₂⟩ := h₂
  choose y hy using fun n => fiberMap_surjective (B := B) (E := E₂) 0 (U (fiberMap (B := B) 1 (g₁ n)))
  let ramp : C(unitInterval, ℝ) := ⟨fun s => s.val, continuous_subtype_val⟩
  let gen : ℕ → Glue U := fun k =>
    if k % 2 = 0 then ⟨g₁ (k / 2), y (k / 2), (hy (k / 2)).symm⟩
    else ⟨0, realPathSmul (B := B) ramp (g₂ (k / 2)), by
      rw [map_zero, U.toAdjointable.map_zero]
      exact (norm_eq_zero.mp (by
        rw [norm_fiberMap, innerR_realPathSmul_left, innerR_realPathSmul_right]
        simp [ramp])).symm⟩
  refine ⟨gen, ?_⟩
  let S := Submodule.span ℂ
    { p : Glue U | ∃ (k : ℕ) (b : C(unitInterval, B)), p = rsmul (gen k) b }
  intro p
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Step 1: approximate `p.fst` using `g₁`, extend to `Glue U` via `gen (2n)`.
  obtain ⟨a₁, ha₁, hda₁⟩ := Metric.mem_closure_iff.mp (hg₁ p.fst) (ε / 4) (by linarith)
  have hlift₁ : ∃ q ∈ S, q.fst = a₁ := by
    refine Submodule.span_induction ?_ ⟨0, S.zero_mem, rfl⟩ ?_ ?_ ha₁
    · rintro _ ⟨n, f, rfl⟩
      let b : C(unitInterval, B) := glueCM f (constHom B (f 1)) (by rw [constHom_apply])
      refine ⟨rsmul (gen (2 * n)) b, Submodule.subset_span ⟨2 * n, b, rfl⟩, ?_⟩
      simp only [gen, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by norm_num : 0 < 2)]
      change rsmul (g₁ n) (leftHalf b) = rsmul (g₁ n) f
      congr 1; ext s
      change glueCM f (constHom B (f 1)) (by rw [constHom_apply])
        ⟨s.val / 2, Set.mem_Icc.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ = f s
      rw [glueCM_apply, ite_eq_left (by change s.val / 2 ≤ 1 / 2; linarith [s.2.2]), clampLeft_div_two]
    · rintro _ _ _ _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩; exact ⟨q₁ + q₂, S.add_mem hq₁ hq₂, rfl⟩
    · rintro c _ _ ⟨q₁, hq₁, rfl⟩; exact ⟨c • q₁, S.smul_mem c hq₁, rfl⟩
  obtain ⟨q₁, hq₁, hq₁_fst⟩ := hlift₁
  -- Step 2: remainder `r = p - q₁` has `‖r.fst‖ < ε/4`, so `‖fiberMap 0 r.snd‖ < ε/4`.
  let r : Glue U := p - q₁
  have hr_fst : ‖r.fst‖ < ε / 4 := by
    change ‖p.fst - q₁.fst‖ < ε / 4
    rw [hq₁_fst]; simpa [dist_eq_norm] using hda₁
  have hr_snd0 : ‖innerR C(unitInterval, B) r.snd r.snd 0‖ < (ε / 4) ^ 2 := by
    have hnorm : √‖innerR C(unitInterval, B) r.snd r.snd 0‖ < ε / 4 := by
      calc √‖innerR C(unitInterval, B) r.snd r.snd 0‖
          = ‖fiberMap (B := B) 0 r.snd‖ := (norm_fiberMap 0 r.snd).symm
        _ = ‖U (fiberMap (B := B) 1 r.fst)‖ := by rw [r.compat]
        _ = ‖fiberMap (B := B) 1 r.fst‖ := U.norm_map _
        _ ≤ ‖r.fst‖ := norm_fiberMap_le (B := B) 1 r.fst
        _ < ε / 4 := hr_fst
    nlinarith [Real.sqrt_nonneg ‖innerR C(unitInterval, B) r.snd r.snd 0‖,
      Real.sq_sqrt (norm_nonneg (innerR C(unitInterval, B) r.snd r.snd 0))]
  -- Step 3: cut off `r.snd` near `0` so it vanishes on `[0, δ/2]` and lies in `span { gen (2m+1) }`.
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousAt_iff.mp
    ((innerR C(unitInterval, B) r.snd r.snd).continuous.continuousAt (x := 0))
    ((ε / 2) ^ 2 - ‖innerR C(unitInterval, B) r.snd r.snd 0‖) (by nlinarith)
  let φ : C(unitInterval, ℝ) :=
    ⟨fun s => min 1 (max 0 ((s.val - δ / 2) / (δ / 2))),
      continuous_const.min (continuous_const.max ((continuous_subtype_val.sub continuous_const).div_const _))⟩
  let qf : C(unitInterval, ℝ) :=
    ⟨fun s => if δ / 2 ≤ s.val then φ s / s.val else 0, by
      refine continuous_iff_continuousAt.mpr fun s => ?_
      by_cases hs : δ / 2 < s.val
      · have hev : ∀ᶠ w in nhds s, δ / 2 < w.val :=
          (isOpen_lt continuous_const continuous_subtype_val).mem_nhds hs
        exact (φ.continuous.continuousAt.div continuous_subtype_val.continuousAt (by linarith)).congr
          (hev.mono fun w hw => by simp [hw.le])
      · by_cases hs' : s.val < δ / 2
        · have hev : ∀ᶠ w in nhds s, w.val < δ / 2 :=
            (isOpen_lt continuous_subtype_val continuous_const).mem_nhds hs'
          exact (continuousAt_const (y := (0 : ℝ))).congr (hev.mono fun w hw => by simp [not_le_of_gt hw])
        · have hseq : s.val = δ / 2 := le_antisymm (not_lt.mp hs) (not_lt.mp hs')
          have hφ0 : φ s = 0 := by simp [φ, hseq]
          rw [Metric.continuousAt_iff]
          intro η hη
          obtain ⟨ρ, hρ, hρ_bd⟩ := Metric.continuousAt_iff.mp (φ.continuous.continuousAt (x := s))
            ((η / 2) * (δ / 2)) (by positivity)
          refine ⟨min ρ (δ / 4), by positivity, fun w hw => ?_⟩
          have hw1 : w.val ≥ δ / 4 := by
            have : |w.val - s.val| < δ / 4 := by
              simpa [Subtype.dist_eq, Real.dist_eq] using hw.trans_le (min_le_right _ _)
            linarith [(abs_lt.mp this).1]
          have hwφ : |φ w| < (η / 2) * (δ / 2) := by
            have := hρ_bd (hw.trans_le (min_le_left _ _))
            simpa [Real.dist_eq, hφ0] using this
          rw [show (if δ / 2 ≤ s.val then φ s / s.val else 0) = 0 by simp [hφ0],
            Real.dist_eq, sub_zero]
          split_ifs
          · rw [abs_div, abs_of_pos (show 0 < w.val by linarith)]
            calc |φ w| / w.val ≤ |φ w| / (δ / 4) := by gcongr
              _ < ((η / 2) * (δ / 2)) / (δ / 4) := by gcongr
              _ = η := by field_simp; ring
          · simpa using hη⟩
  have hM_pos : (0 : ℝ) < ‖qf‖ + 1 := by positivity
  obtain ⟨a₂, ha₂, hda₂⟩ := Metric.mem_closure_iff.mp (hg₂ r.snd) (ε / (2 * (‖qf‖ + 1))) (by positivity)
  have hlift₂ : ∃ q ∈ S, q.fst = 0 ∧ q.snd = realPathSmul (B := B) φ a₂ := by
    -- Wait: `realPathSmul φ a₂` for `a₂ ∈ span { g₂ m ⬝ h }` equals `∑ rsmul (0, ramp • g₂ m) (rightExtend (qf • h))`!
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha₂
    · rintro _ ⟨m, h, rfl⟩
      let h' : C(unitInterval, B) := ⟨fun s => (qf s) • h s, qf.continuous.smul h.continuous⟩
      have hb0 : (0 : C(unitInterval, B)) 1 = h' 0 := by
        change (0 : B) = qf 0 • h 0
        have hqf0 : qf 0 = 0 := by change (if δ / 2 ≤ (0 : ℝ) then _ else 0) = 0; rw [ite_eq_right (show ¬δ / 2 ≤ (0 : ℝ) by linarith)]
        rw [hqf0, zero_smul]
      let b : C(unitInterval, B) := glueCM 0 h' hb0
      refine ⟨rsmul (gen (2 * m + 1)) b, Submodule.subset_span ⟨2 * m + 1, b, rfl⟩,
        by dsimp only [gen]; rw [ite_eq_right (by omega)]; exact rsmul_zero_left _, ?_⟩
      dsimp only [gen]; rw [ite_eq_right (by omega)]
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
      refine sub_eq_zero.mp ((innerR_self_eq_zero_iff (B := C(unitInterval, B)) _).mp (ContinuousMap.ext fun s => ?_))
      have hright : rightHalf b s = h' s := by
        change glueCM 0 h' hb0 ⟨(1 + s.val) / 2, _⟩ = h' s
        rw [glueCM_apply]
        by_cases hs0 : s.val = 0
        · have : s = 0 := Subtype.ext hs0
          rw [this]; simp [h', qf, show ¬δ / 2 ≤ (0 : ℝ) by linarith]
        · rw [ite_eq_right (by change ¬(1 + s.val) / 2 ≤ 1 / 2; linarith [lt_of_le_of_ne s.2.1 (Ne.symm hs0)]),
            clampRight_mid]
      have hmul : s.val * qf s = φ s := by
        change s.val * (if δ / 2 ≤ s.val then φ s / s.val else 0) = φ s
        by_cases hs : δ / 2 ≤ s.val
        · simp only [hs, ↓reduceIte]; field_simp [show s.val ≠ 0 by linarith]
        · simp only [hs, ↓reduceIte, mul_zero, φ]
          have hneg : (s.val - δ / 2) / (δ / 2) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          simp [max_eq_left hneg]
      change innerR C(unitInterval, B) (rsmul (realPathSmul ramp (g₂ m)) (rightHalf b) -
          realPathSmul φ (rsmul (g₂ m) h))
        (rsmul (realPathSmul ramp (g₂ m)) (rightHalf b) -
          realPathSmul φ (rsmul (g₂ m) h)) s = 0
      rw [innerR_sub_left, innerR_sub_right, innerR_sub_right]
      simp only [ContinuousMap.sub_apply, innerR_rsmul_left, innerR_rsmul_right,
        innerR_realPathSmul_left, innerR_realPathSmul_right, ContinuousMap.mul_apply,
        ContinuousMap.star_apply, hright]
      simp only [h', ramp, ContinuousMap.coe_mk, ← Complex.coe_smul,
        star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul]
      have h1 : (qf s : ℂ) * (s.val : ℂ) = (φ s : ℂ) := by exact_mod_cast (by linarith [hmul])
      have h2 : (s.val : ℂ) * (qf s : ℂ) = (φ s : ℂ) := by exact_mod_cast hmul
      have ht1 : (qf s : ℂ) * ((s.val : ℂ) * (s.val : ℂ) * (qf s : ℂ)) = (φ s : ℂ) * (φ s : ℂ) := by
        calc (qf s : ℂ) * ((s.val : ℂ) * (s.val : ℂ) * (qf s : ℂ))
            = ((qf s : ℂ) * (s.val : ℂ)) * ((s.val : ℂ) * (qf s : ℂ)) := by ring
          _ = (φ s : ℂ) * (φ s : ℂ) := by rw [h1, h2]
      have ht2 : (φ s : ℂ) * (s.val : ℂ) * (qf s : ℂ) = (φ s : ℂ) * (φ s : ℂ) := by
        rw [mul_assoc, h2]
      have ht3 : (qf s : ℂ) * ((s.val : ℂ) * (φ s : ℂ)) = (φ s : ℂ) * (φ s : ℂ) := by
        rw [← mul_assoc, h1]
      rw [ht1, ht2, ht3]; simp only [mul_assoc]; abel
    · exact ⟨0, S.zero_mem, rfl, by
        exact (norm_eq_zero.mp (by
          rw [norm_eq_sqrt_norm_innerR_self (B := C(unitInterval, B)),
            show innerR C(unitInterval, B) (realPathSmul φ (0 : E₂)) (realPathSmul φ (0 : E₂)) = 0 from
              ContinuousMap.ext fun s => by rw [innerR_realPathSmul_left, innerR_realPathSmul_right]; simp]
          simp) : realPathSmul φ (0 : E₂) = 0).symm⟩
    · rintro u₁ u₂ _ _ ⟨q₁', hq₁', hf₁, hs₁⟩ ⟨q₂', hq₂', hf₂, hs₂⟩
      refine ⟨q₁' + q₂', S.add_mem hq₁' hq₂', by change q₁'.fst + q₂'.fst = 0; simp [hf₁, hf₂], ?_⟩
      refine sub_eq_zero.mp ((innerR_self_eq_zero_iff (B := C(unitInterval, B)) _).mp (ContinuousMap.ext fun s => ?_))
      change innerR C(unitInterval, B) ((q₁'.snd + q₂'.snd) - realPathSmul φ (u₁ + u₂))
        ((q₁'.snd + q₂'.snd) - realPathSmul φ (u₁ + u₂)) s = 0
      rw [hs₁, hs₂, innerR_sub_left, innerR_sub_right, innerR_sub_right,
        innerR_add_left, innerR_add_right, innerR_add_right]
      simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply,
        innerR_realPathSmul_left, innerR_realPathSmul_right,
        innerR_add_left, innerR_add_right, smul_add]
      abel
    · rintro c u _ ⟨q₁', hq₁', hf₁, hs₁⟩
      refine ⟨c • q₁', S.smul_mem c hq₁', by change c • q₁'.fst = 0; simp [hf₁], ?_⟩
      refine sub_eq_zero.mp ((innerR_self_eq_zero_iff (B := C(unitInterval, B)) _).mp (ContinuousMap.ext fun s => ?_))
      change innerR C(unitInterval, B) ((c • q₁'.snd) - realPathSmul φ (c • u))
        ((c • q₁'.snd) - realPathSmul φ (c • u)) s = 0
      rw [hs₁, innerR_sub_left, innerR_sub_right, innerR_sub_right,
        innerR_smul_left, innerR_smul_right]
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        innerR_realPathSmul_left, innerR_realPathSmul_right,
        innerR_smul_left, innerR_smul_right,
        smul_comm (φ s) c, smul_comm (φ s) (star c)]
      abel
  obtain ⟨q₂, hq₂, hq₂_fst, hq₂_snd⟩ := hlift₂
  refine ⟨q₁ + q₂, S.add_mem hq₁ hq₂, ?_⟩
  rw [dist_eq_norm, show p - (q₁ + q₂) = r - q₂ by dsimp only [r]; abel]
  change max ‖r.fst - q₂.fst‖ ‖r.snd - q₂.snd‖ < ε
  refine max_lt (by rw [hq₂_fst, sub_zero]; linarith) ?_
  rw [hq₂_snd]
  have hφ_mem : ∀ s, 0 ≤ φ s ∧ φ s ≤ 1 := fun s =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hgoal : ‖r.snd - realPathSmul (B := B) φ a₂‖ < ε := by
    calc ‖r.snd - realPathSmul (B := B) φ a₂‖
        = ‖(r.snd - realPathSmul (B := B) φ r.snd) + (realPathSmul (B := B) φ r.snd - realPathSmul (B := B) φ a₂)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖r.snd - realPathSmul (B := B) φ r.snd‖ + ‖realPathSmul (B := B) φ r.snd - realPathSmul (B := B) φ a₂‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add ?_ ?_
          · have hsq : ‖r.snd - realPathSmul (B := B) φ r.snd‖ ^ 2 < (ε / 2) ^ 2 := by
              rw [norm_sq_eq_norm_innerR_self (B := C(unitInterval, B))]
              have hlt : ∃ M < (ε / 2) ^ 2, ∀ s : unitInterval,
                  ‖innerR C(unitInterval, B) (r.snd - realPathSmul (B := B) φ r.snd)
                    (r.snd - realPathSmul (B := B) φ r.snd) s‖ ≤ M := by
                have hval : ∀ s, innerR C(unitInterval, B) (r.snd - realPathSmul (B := B) φ r.snd)
                    (r.snd - realPathSmul (B := B) φ r.snd) s =
                    ((1 - φ s) ^ 2) • innerR C(unitInterval, B) r.snd r.snd s := fun s => by
                  simp only [innerR_sub_left, innerR_sub_right, ContinuousMap.sub_apply,
                    innerR_realPathSmul_left, innerR_realPathSmul_right, smul_smul]
                  rw [show (1 - φ s) ^ 2 = 1 - φ s - (φ s - φ s * φ s) by ring,
                    sub_smul, sub_smul, sub_smul, one_smul]
                let g : unitInterval → ℝ := fun s =>
                  ‖((1 - φ s) ^ 2) • innerR C(unitInterval, B) r.snd r.snd s‖
                have hg_cont : Continuous g :=
                  (((continuous_const.sub φ.continuous).pow 2).smul
                    (innerR C(unitInterval, B) r.snd r.snd).continuous).norm
                obtain ⟨s₀, -, hs₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg_cont.continuousOn
                refine ⟨g s₀, ?_, fun s => by rw [hval s]; exact hs₀_max (Set.mem_univ s)⟩
                dsimp only [g]
                rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
                by_cases hs : δ ≤ s₀.val
                · have hφ1 : φ s₀ = 1 := by
                    have h1 : 1 ≤ (s₀.val - δ / 2) / (δ / 2) := (one_le_div (by linarith)).mpr (by linarith)
                    change min 1 (max 0 ((s₀.val - δ / 2) / (δ / 2))) = 1
                    rw [max_eq_right (le_trans zero_le_one h1), min_eq_left h1]
                  rw [hφ1, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
                  exact sq_pos_of_pos (by linarith)
                · have hdist : dist s₀ (0 : unitInterval) < δ := by
                    simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg s₀.2.1] using lt_of_not_ge hs
                  have hnorm_lt : ‖innerR C(unitInterval, B) r.snd r.snd s₀‖ < (ε / 2) ^ 2 := by
                    have := norm_sub_norm_le (innerR C(unitInterval, B) r.snd r.snd s₀)
                      (innerR C(unitInterval, B) r.snd r.snd 0)
                    have hbd0' : ‖innerR C(unitInterval, B) r.snd r.snd s₀ -
                        innerR C(unitInterval, B) r.snd r.snd 0‖ <
                        (ε / 2) ^ 2 - ‖innerR C(unitInterval, B) r.snd r.snd 0‖ := by
                      simpa [dist_eq_norm] using hδ_bd hdist
                    linarith
                  have hsq1 : (1 - φ s₀) ^ 2 ≤ 1 := by nlinarith [hφ_mem s₀]
                  calc (1 - φ s₀) ^ 2 * ‖innerR C(unitInterval, B) r.snd r.snd s₀‖
                      ≤ 1 * ‖innerR C(unitInterval, B) r.snd r.snd s₀‖ :=
                        mul_le_mul_of_nonneg_right hsq1 (norm_nonneg _)
                    _ = ‖innerR C(unitInterval, B) r.snd r.snd s₀‖ := one_mul _
                    _ < (ε / 2) ^ 2 := hnorm_lt
              obtain ⟨M, hM, hbd⟩ := hlt
              exact (ContinuousMap.norm_le _ (by
                have := norm_nonneg (innerR C(unitInterval, B) (r.snd - realPathSmul (B := B) φ r.snd)
                  (r.snd - realPathSmul (B := B) φ r.snd) 0)
                exact this.trans (hbd 0)) |>.mpr hbd).trans_lt hM
            nlinarith [norm_nonneg (r.snd - realPathSmul (B := B) φ r.snd)]
          · have hsq : ‖realPathSmul (B := B) φ r.snd - realPathSmul (B := B) φ a₂‖ ≤ ‖r.snd - a₂‖ := by
              have h2 : ‖realPathSmul (B := B) φ r.snd - realPathSmul (B := B) φ a₂‖ ^ 2 ≤ ‖r.snd - a₂‖ ^ 2 := by
                rw [norm_sq_eq_norm_innerR_self (B := C(unitInterval, B)),
                  norm_sq_eq_norm_innerR_self (B := C(unitInterval, B))]
                refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
                have : innerR C(unitInterval, B) (realPathSmul (B := B) φ r.snd - realPathSmul (B := B) φ a₂)
                    (realPathSmul (B := B) φ r.snd - realPathSmul (B := B) φ a₂) s =
                    ((φ s) ^ 2) • innerR C(unitInterval, B) (r.snd - a₂) (r.snd - a₂) s := by
                  simp only [innerR_sub_left, innerR_sub_right, ContinuousMap.sub_apply,
                    innerR_realPathSmul_left, innerR_realPathSmul_right, smul_smul, ← sq, smul_sub]
                rw [this, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
                have hφ1 : (φ s) ^ 2 ≤ 1 := by nlinarith [hφ_mem s]
                exact (mul_le_mul_of_nonneg_right hφ1 (norm_nonneg _)).trans
                  (by rw [one_mul]; exact ContinuousMap.norm_coe_le_norm _ s)
              nlinarith [norm_nonneg (realPathSmul (B := B) φ r.snd - realPathSmul (B := B) φ a₂), norm_nonneg (r.snd - a₂)]
            have hda : ‖r.snd - a₂‖ < ε / (2 * (‖qf‖ + 1)) := by simpa [dist_eq_norm] using hda₂
            have hle : ε / (2 * (‖qf‖ + 1)) ≤ ε / 2 :=
              div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith [norm_nonneg qf])
            linarith
      _ = ε := add_halves ε
  exact hgoal

lemma adjointable_finset_sum_apply {B' E' F' ι : Type*}
    [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B'ᵐᵒᵖ E'] [CStarModule B'ᵐᵒᵖ E']
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul B'ᵐᵒᵖ F'] [CStarModule B'ᵐᵒᵖ F']
    (s : Finset ι) (f : ι → Adjointable B' E' F') (x : E') :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Adjointable.add_apply, ih]

private lemma cstarMatrix_norm_le_sum {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {m : ℕ} (M : Matrix (Fin m) (Fin m) A) :
    ‖CStarMatrix.ofMatrix M‖ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ := by
  rw [← NonUnitalStarAlgHom.norm_map (cstarMatrixToAdjointable A m)
    (cstarMatrixToAdjointable_injective m)]
  have hdecomp : cstarMatrixToAdjointable A m (CStarMatrix.ofMatrix M) =
      ∑ i : Fin m, ∑ j : Fin m,
        cstarMatrixToAdjointable A m (CStarMatrix.ofMatrix (Matrix.single i j (M i j))) := by
    have hM : CStarMatrix.ofMatrix M = ∑ i : Fin m, ∑ j : Fin m,
        CStarMatrix.ofMatrix (Matrix.single i j (M i j)) :=
      congrArg CStarMatrix.ofMatrix (Matrix.ext fun r c => by
        change M r c = (∑ i : Fin m, ∑ j : Fin m, Matrix.single i j (M i j)) r c
        simp [Matrix.sum_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single r]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ r) h)
    rw [hM, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_sum _ _ _
  rw [hdecomp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  refine (Adjointable.norm_le_iff (norm_nonneg _)).mpr fun v => ?_
  have hnorm_v : ∀ k : Fin m, ‖(v k).unop‖ ≤ ‖v‖ := fun k => by
    rw [norm_eq_sqrt_norm_innerR_self (B := A) v]
    have hle : ‖star (v k).unop * (v k).unop‖ ≤
        ‖∑ l : Fin m, star (v l).unop * (v l).unop‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg
        (Finset.single_le_sum (fun l _ => star_mul_self_nonneg (v l).unop) (Finset.mem_univ k))
        (star_mul_self_nonneg (v k).unop)
    rw [CStarRing.norm_star_mul_self] at hle
    have hinner_eq : innerR A v v = ∑ l : Fin m, star (v l).unop * (v l).unop := by
      simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def,
        Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_star]
    rw [hinner_eq]
    exact (Real.sqrt_le_sqrt hle).trans_eq' (Real.sqrt_mul_self (norm_nonneg _))
  have happ : ∀ k : Fin m, ((cstarMatrixToAdjointable A m
      (CStarMatrix.ofMatrix (Matrix.single i j (M i j))) v) k).unop =
      if k = i then M i j * (v j).unop else 0 := fun k => by
    simp only [cstarMatrixToAdjointable, NonUnitalStarAlgHom.coe_mk', NonUnitalAlgHom.coe_mk,
      Matrix.single_apply, CStarMatrix.ofMatrix_apply,
      WithCStarModule.equiv_symm_pi_apply, MulOpposite.unop_op]
    rw [Finset.sum_eq_single j]
    · simp [eq_comm]
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hnorm_out : ‖cstarMatrixToAdjointable A m
      (CStarMatrix.ofMatrix (Matrix.single i j (M i j))) v‖ =
      ‖M i j * (v j).unop‖ := by
    rw [norm_eq_sqrt_norm_innerR_self (B := A)]
    have hsum_eq : innerR A (cstarMatrixToAdjointable A m
        (CStarMatrix.ofMatrix (Matrix.single i j (M i j))) v)
        (cstarMatrixToAdjointable A m
        (CStarMatrix.ofMatrix (Matrix.single i j (M i j))) v) =
        star (M i j * (v j).unop) * (M i j * (v j).unop) := by
      simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def,
        Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_star, happ, apply_ite]
      simp
    rw [hsum_eq, CStarRing.norm_star_mul_self, Real.sqrt_mul_self (norm_nonneg _)]
  rw [hnorm_out]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hnorm_v j) (norm_nonneg _))

/-- Gram-matrix norm continuity for any finite-rank operator `R = ∑ θ_{a_i, b_i}` on a complete
Hilbert `C(unitInterval, B)`-module: `‖R_t‖` is continuous in `t`. -/
lemma continuous_norm_fiber_finiteRank {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C(unitInterval, B)ᵐᵒᵖ E]
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E] [CompleteSpace E]
    {m : ℕ} (a b : Fin m → E) :
    Continuous fun t : unitInterval =>
      ‖∑ i : Fin m, rankOne (B := B) (fiberMap (B := B) t (a i)) (fiberMap (B := B) t (b i))‖ := by
  let U := Unitization ℂ C(unitInterval, B)
  let : NormedAddCommGroup (StdFinite m U) :=
    @WithCStarModule.instNormedAddCommGroupForall Uᵐᵒᵖ _ _ (Fin m) (fun _ => Uᵐᵒᵖ) _ _ _ _
      (fun _ => WithCStarModule.instCStarModule) _
  let inrU : C(unitInterval, B) →⋆ₙₐ[ℂ] U := Unitization.inrNonUnitalStarAlgHom ℂ C(unitInterval, B)
  let Ga : CStarMatrix (Fin m) (Fin m) C(unitInterval, B) :=
    CStarMatrix.ofMatrix fun i j => innerR C(unitInterval, B) (a i) (a j)
  let Gb : CStarMatrix (Fin m) (Fin m) C(unitInterval, B) :=
    CStarMatrix.ofMatrix fun i j => innerR C(unitInterval, B) (b i) (b j)
  let φ : CStarMatrix (Fin m) (Fin m) C(unitInterval, B) →⋆ₙₐ[ℂ]
      Adjointable U (StdFinite m U) (StdFinite m U) :=
    (cstarMatrixToAdjointable U m).comp (CStarMatrix.mapₙₐ inrU)
  have hφG_nn : 0 ≤ φ Gb := by
    have hinj_inr : Function.Injective inrU := Unitization.inr_injective (R := ℂ)
    have hinj_φ : Function.Injective φ :=
      (cstarMatrixToAdjointable_injective m).comp fun M N h => by
        ext i j t; exact congrArg (fun f : C(unitInterval, B) => f t)
          (hinj_inr (congrFun (congrFun h i) j))
    rw [← map_zero φ]
    exact (NonUnitalStarAlgHom.map_le_map_iff φ hinj_φ).mpr (gram_cstarMatrix_nonneg b)
  obtain ⟨S, hS_eq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hφG_nn
  let e : Fin m → StdFinite m U := fun i =>
    (WithCStarModule.equiv Uᵐᵒᵖ _).symm (Pi.single i (MulOpposite.op 1))
  let Rb : CStarMatrix (Fin m) (Fin m) U := CStarMatrix.ofMatrix fun k i => ((S (e i)) k).unop
  have hRb_eq : star Rb * Rb = CStarMatrix.mapₙₐ inrU Gb := by
    refine congrArg CStarMatrix.ofMatrix (funext fun i => funext fun j => ?_)
    have hlhs : innerR U (e i) ((φ Gb) (e j)) = inrU (innerR C(unitInterval, B) (b i) (b j)) := by
      simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def,
        WithCStarModule.equiv_symm_pi_apply, Finset.unop_sum, MulOpposite.unop_mul,
        MulOpposite.unop_star, e, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp [φ, cstarMatrixToAdjointable, Gb, inrU, Pi.single_apply]; rfl
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hrhs : innerR U (e i) ((φ Gb) (e j)) = ∑ k : Fin m, star (Rb k i) * Rb k j := by
      rw [hS_eq]
      change innerR U (e i) (S.adjointFun (S (e j))) = _
      rw [← S.inner_map_left]
      simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def,
        Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_star, Rb]
      rfl
    exact hrhs.symm.trans hlhs
  let H : CStarMatrix (Fin m) (Fin m) U := Rb * CStarMatrix.mapₙₐ inrU Ga * star Rb
  let U' := Unitization ℂ B
  let inrB : B →⋆ₙₐ[ℂ] U' := Unitization.inrNonUnitalStarAlgHom ℂ B
  have heq : ∀ t : unitInterval,
      ‖∑ i : Fin m, rankOne (B := B) (fiberMap (B := B) t (a i)) (fiberMap (B := B) t (b i))‖ ^ 2 =
        ‖CStarMatrix.ofMatrix fun i j => Unitization.starMap (evalHom B t) (H i j)‖ := fun t => by
    let F := Pushforward C(unitInterval, B) B E (evalHom B t)
    let FU := Pushforward B U' F inrB
    let pHom : Adjointable B F F →⋆ₙₐ[ℂ] Adjointable U' FU FU :=
      { toFun := pushforwardOp inrB
        map_smul' := pushforwardOp_smul inrB
        map_zero' := pushforwardOp_zero inrB
        map_add' := pushforwardOp_add inrB
        map_mul' := pushforwardOp_comp inrB
        map_star' := pushforwardOp_adj inrB }
    have hp_inj : Function.Injective pHom := by
      intro X Y h
      refine Adjointable.ext fun x => eq_of_forall_innerR_eq B fun y => ?_
      have heq_in := congrArg (fun T => pushInner inrB (T (pushTmul inrB x 1)) (pushTmul inrB y 1)) h
      change pushInner inrB (pushforwardOp inrB X (pushTmul inrB x 1)) (pushTmul inrB y 1) =
        pushInner inrB (pushforwardOp inrB Y (pushTmul inrB x 1)) (pushTmul inrB y 1) at heq_in
      rw [pushforwardOp_tmul, pushforwardOp_tmul] at heq_in
      simp only [pushInner_tmul, star_one, one_mul, mul_one] at heq_in
      exact Unitization.inr_injective (R := ℂ) heq_in
    let au : Fin m → FU := fun i => pushTmul inrB (fiberMap (B := B) t (a i)) 1
    let bu : Fin m → FU := fun i => pushTmul inrB (fiberMap (B := B) t (b i)) 1
    let Sa : Adjointable U' (StdFinite m U') FU := synthOp au
    let Sb : Adjointable U' (StdFinite m U') FU := synthOp bu
    have hpush_rank : pHom (∑ i : Fin m, rankOne (B := B) (fiberMap (B := B) t (a i)) (fiberMap (B := B) t (b i))) =
        Sa.comp Sb.adj := by
      rw [map_sum]
      have hterm : ∀ i : Fin m,
          pHom (rankOne (B := B) (fiberMap (B := B) t (a i)) (fiberMap (B := B) t (b i))) =
            rankOne (B := U') (au i) (bu i) := fun i =>
        pushforwardOp_ext inrB fun z b' => by
          change (pushforwardOp inrB (rankOne (B := B) (fiberMap (B := B) t (a i)) (fiberMap (B := B) t (b i))))
              (pushTmul inrB z b') = (rankOne (B := U') (au i) (bu i)) (pushTmul inrB z b')
          rw [pushforwardOp_tmul]
          change pushTmul inrB (rsmul (fiberMap t (a i)) (innerR B (fiberMap t (b i)) z)) b' =
            pushRsmul inrB (pushInner inrB (pushTmul inrB (fiberMap t (b i)) 1) (pushTmul inrB z b'))
              (pushTmul inrB (fiberMap t (a i)) 1)
          rw [pushTmul_rsmul_eq, pushRsmul_tmul, pushInner_tmul, star_one, one_mul, one_mul]
      refine (Finset.sum_congr rfl fun i _ => hterm i).trans (Adjointable.ext fun v => by
        rw [adjointable_finset_sum_apply]
        change ∑ i : Fin m, rsmul (au i) (innerR U' (bu i) v) = Sa (Sb.adj v)
        simp [Sa, Sb, synthOp])

    let evU : U →⋆ₐ[ℂ] U' := Unitization.starMap (evalHom B t)
    let evMat : CStarMatrix (Fin m) (Fin m) U →⋆ₙₐ[ℂ] CStarMatrix (Fin m) (Fin m) U' :=
      CStarMatrix.mapₙₐ evU.toNonUnitalStarAlgHom
    have hev_inr : ∀ g : C(unitInterval, B), evU (inrU g) = inrB (g t) := fun g => Unitization.starMap_inr (evalHom B t) g
    have hGa_t : Sa.adj.comp Sa = cstarMatrixToAdjointable U' m (evMat (CStarMatrix.mapₙₐ inrU Ga)) := by
      refine Adjointable.ext fun v => ?_; ext i
      change MulOpposite.op (innerR U' (au i) (∑ j : Fin m, rsmul (au j) (v j).unop)) =
        MulOpposite.op (∑ j : Fin m, evU (inrU (innerR C(unitInterval, B) (a i) (a j))) * (v j).unop)
      congr 1; rw [innerR_sum_right]
      exact Finset.sum_congr rfl fun j _ => by
        rw [innerR_rsmul_right, hev_inr]
        change pushInner inrB (pushTmul inrB (fiberMap t (a i)) 1) (pushTmul inrB (fiberMap t (a j)) 1) * _ = _
        rw [pushInner_tmul, star_one, one_mul, mul_one, innerR_fiberMap]
    have hGb_t : Sb.adj.comp Sb = cstarMatrixToAdjointable U' m (evMat (CStarMatrix.mapₙₐ inrU Gb)) := by
      refine Adjointable.ext fun v => ?_; ext i
      change MulOpposite.op (innerR U' (bu i) (∑ j : Fin m, rsmul (bu j) (v j).unop)) =
        MulOpposite.op (∑ j : Fin m, evU (inrU (innerR C(unitInterval, B) (b i) (b j))) * (v j).unop)
      congr 1; rw [innerR_sum_right]
      exact Finset.sum_congr rfl fun j _ => by
        rw [innerR_rsmul_right, hev_inr]
        change pushInner inrB (pushTmul inrB (fiberMap t (b i)) 1) (pushTmul inrB (fiberMap t (b j)) 1) * _ = _
        rw [pushInner_tmul, star_one, one_mul, mul_one, innerR_fiberMap]
    have hRb_t : star (evMat Rb) * evMat Rb = evMat (CStarMatrix.mapₙₐ inrU Gb) := by
      rw [← map_star, ← map_mul, hRb_eq]
    let Rb_t : Adjointable U' (StdFinite m U') (StdFinite m U') :=
      cstarMatrixToAdjointable U' m (evMat Rb)
    let T : Adjointable U' (StdFinite m U') FU := Sa.comp Rb_t.adj
    have hTT : T.comp T.adj = (Sa.comp Sb.adj).comp (Sa.comp Sb.adj).adj := by
      have hmid : Rb_t.adj.comp Rb_t = Sb.adj.comp Sb := by
        rw [hGb_t, ← hRb_t, map_mul, map_star]; rfl
      change (Sa.comp Rb_t.adj).comp (Rb_t.comp Sa.adj) = (Sa.comp Sb.adj).comp (Sb.comp Sa.adj)
      calc (Sa.comp Rb_t.adj).comp (Rb_t.comp Sa.adj)
          = Sa.comp ((Rb_t.adj.comp Rb_t).comp Sa.adj) := Adjointable.ext fun _ => rfl
        _ = Sa.comp ((Sb.adj.comp Sb).comp Sa.adj) := by rw [hmid]
        _ = (Sa.comp Sb.adj).comp (Sb.comp Sa.adj) := Adjointable.ext fun _ => rfl
    have hTsT : T.adj.comp T = cstarMatrixToAdjointable U' m (evMat H) := by
      change (Rb_t.comp Sa.adj).comp (Sa.comp Rb_t.adj) = _
      calc (Rb_t.comp Sa.adj).comp (Sa.comp Rb_t.adj)
          = (Rb_t.comp (Sa.adj.comp Sa)).comp Rb_t.adj := Adjointable.ext fun _ => rfl
        _ = (Rb_t.comp (cstarMatrixToAdjointable U' m (evMat (CStarMatrix.mapₙₐ inrU Ga)))).comp Rb_t.adj := by
            rw [hGa_t]
        _ = cstarMatrixToAdjointable U' m (evMat H) := by
            simp only [Rb_t, H, map_mul, map_star]; rfl
    have hnorm_p : ‖∑ i : Fin m, rankOne (B := B) (fiberMap (B := B) t (a i)) (fiberMap (B := B) t (b i))‖ =
        ‖Sa.comp Sb.adj‖ := by
      rw [← hpush_rank]
      exact (NonUnitalStarAlgHom.norm_map pHom hp_inj _).symm
    have hnorm_sq : ‖Sa.comp Sb.adj‖ ^ 2 = ‖T.adj.comp T‖ := by
      have h1 : ‖(Sa.comp Sb.adj).comp (Sa.comp Sb.adj).adj‖ = ‖Sa.comp Sb.adj‖ ^ 2 := by
        have := Adjointable.norm_adj_comp_self (Sa.comp Sb.adj).adj
        rw [Adjointable.adj_adj, Adjointable.norm_adj] at this
        simpa [sq] using this
      have h2 : ‖T.comp T.adj‖ = ‖T‖ ^ 2 := by
        have := Adjointable.norm_adj_comp_self T.adj
        rw [Adjointable.adj_adj, Adjointable.norm_adj] at this
        rw [sq]; exact this
      have h3 : ‖T.adj.comp T‖ = ‖T‖ ^ 2 := by
        simp [sq]
      rw [← h1, ← hTT, h2, ← h3]
    rw [hnorm_p, hnorm_sq, hTsT]
    exact NonUnitalStarAlgHom.norm_map (cstarMatrixToAdjointable U' m)
      (cstarMatrixToAdjointable_injective m) (evMat H)
  have hcont_H : Continuous fun t : unitInterval =>
      ‖CStarMatrix.ofMatrix fun i j => Unitization.starMap (evalHom B t) (H i j)‖ := by
    let Hcm : C(unitInterval, CStarMatrix (Fin m) (Fin m) U') :=
      ⟨fun t => CStarMatrix.ofMatrix fun i j => Unitization.starMap (evalHom B t) (H i j), by
        refine continuous_iff_continuousAt.mpr fun t₀ => ?_
        by_cases hm : m = 0
        · subst hm
          rw [Metric.continuousAt_iff]
          intro ε hε
          refine ⟨1, one_pos, fun t _ => ?_⟩
          have : (CStarMatrix.ofMatrix fun i j : Fin 0 => Unitization.starMap (evalHom B t) (H i j)) =
              CStarMatrix.ofMatrix fun i j : Fin 0 => Unitization.starMap (evalHom B t₀) (H i j) :=
            congrArg CStarMatrix.ofMatrix (funext fun i => Fin.elim0 i)
          rw [this, dist_self]; exact hε
        · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
          have : Nonempty (Fin m × Fin m) := ⟨(⟨0, Nat.pos_of_ne_zero hm⟩, ⟨0, Nat.pos_of_ne_zero hm⟩)⟩
          rw [Metric.continuousAt_iff]
          intro ε hε
          have hcont_entry : ∀ i j : Fin m,
              ContinuousAt (fun t : unitInterval => Unitization.starMap (evalHom B t) (H i j)) t₀ := by
            intro i j
            have hfun : (fun t : unitInterval => Unitization.starMap (evalHom B t) (H i j)) =
                fun t => Unitization.inl (H i j).fst + Unitization.inr ((H i j).snd t) := funext fun t => by
              cases H i j using Unitization.ind with
              | inl_add_inr c g =>
                simp [Unitization.algebraMap_eq_inl, evalHom]; rfl
            rw [hfun]
            have hinr_cont : Continuous inrB :=
              AddMonoidHomClass.continuous_of_bound inrB.toNonUnitalAlgHom.toAddMonoidHom 1
                (fun b => by rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le inrB b)
            exact (continuous_const.add (hinr_cont.comp (H i j).snd.continuous)).continuousAt
          have hball : ∀ i j : Fin m, ∃ δ > 0, ∀ t, dist t t₀ < δ →
              ‖Unitization.starMap (evalHom B t) (H i j) -
                Unitization.starMap (evalHom B t₀) (H i j)‖ < ε / ((m : ℝ) ^ 2 + 1) := fun i j => by
            obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hcont_entry i j)
              (ε / ((m : ℝ) ^ 2 + 1)) (by positivity)
            exact ⟨δ, hδ, fun t ht => by simpa [dist_eq_norm] using hd ht⟩
          choose δ hδ hd using hball
          let δ₀ := Finset.univ.inf' Finset.univ_nonempty fun q : Fin m × Fin m => δ q.1 q.2
          have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun q _ => hδ q.1 q.2
          refine ⟨δ₀, hδ₀, fun t ht => ?_⟩
          rw [dist_eq_norm]
          calc ‖CStarMatrix.ofMatrix (fun i j => Unitization.starMap (evalHom B t) (H i j)) -
                  CStarMatrix.ofMatrix (fun i j => Unitization.starMap (evalHom B t₀) (H i j))‖
              ≤ ∑ i : Fin m, ∑ j : Fin m,
                  ‖Unitization.starMap (evalHom B t) (H i j) -
                    Unitization.starMap (evalHom B t₀) (H i j)‖ :=
                cstarMatrix_norm_le_sum (fun i j => Unitization.starMap (evalHom B t) (H i j) -
                  Unitization.starMap (evalHom B t₀) (H i j))
            _ < ∑ _i : Fin m, ∑ _j : Fin m, ε / ((m : ℝ) ^ 2 + 1) := by
                refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
                  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
                    hd i j t (ht.trans_le (Finset.inf'_le _ (Finset.mem_univ (i, j))))
            _ = (m : ℝ) ^ 2 * (ε / ((m : ℝ) ^ 2 + 1)) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ < ε := by
                rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
                calc (m : ℝ) ^ 2 * ε < ((m : ℝ) ^ 2 + 1) * ε :=
                      mul_lt_mul_of_pos_right (lt_add_one _) hε
                  _ = ε * ((m : ℝ) ^ 2 + 1) := mul_comm _ _⟩
    exact Hcm.continuous.norm
  have hsqrt : (fun t : unitInterval =>
      ‖∑ i : Fin m, rankOne (B := B) (fiberMap (B := B) t (a i)) (fiberMap (B := B) t (b i))‖) =
      fun t => √‖CStarMatrix.ofMatrix fun i j => Unitization.starMap (evalHom B t) (H i j)‖ :=
    funext fun t => by rw [← heq t, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt]
  exact Real.continuous_sqrt.comp hcont_H

private lemma leftHalf_innerR_glue (p q : Glue U) :
    leftHalf (innerR C(unitInterval, B) p q) = innerR C(unitInterval, B) p.fst q.fst :=
  ContinuousMap.ext fun t => by
    have hpq : innerR C(unitInterval, B) p.fst q.fst 1 = innerR C(unitInterval, B) p.snd q.snd 0 := by
      rw [← innerR_fiberMap 1, ← innerR_fiberMap 0, ← U.inner_map_map, p.compat, q.compat]
    change glueCM (innerR C(unitInterval, B) p.fst q.fst)
      (innerR C(unitInterval, B) p.snd q.snd) hpq
      ⟨t.val / 2, Set.mem_Icc.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ =
      innerR C(unitInterval, B) p.fst q.fst t
    rw [glueCM_apply, ite_eq_left (by change t.val / 2 ≤ 1 / 2; linarith [t.2.2]), clampLeft_div_two]

private lemma rightHalf_innerR_glue (p q : Glue U) :
    rightHalf (innerR C(unitInterval, B) p q) = innerR C(unitInterval, B) p.snd q.snd :=
  ContinuousMap.ext fun t => by
    have hpq : innerR C(unitInterval, B) p.fst q.fst 1 = innerR C(unitInterval, B) p.snd q.snd 0 := by
      rw [← innerR_fiberMap 1, ← innerR_fiberMap 0, ← U.inner_map_map, p.compat, q.compat]
    change glueCM (innerR C(unitInterval, B) p.fst q.fst)
      (innerR C(unitInterval, B) p.snd q.snd) hpq
      ⟨(1 + t.val) / 2, Set.mem_Icc.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ =
      innerR C(unitInterval, B) p.snd q.snd t
    rw [glueCM_apply]
    by_cases ht0 : t.val = 0
    · have ht0' : t = 0 := Subtype.ext ht0
      rw [ht0', show (⟨(1 + (0 : unitInterval).val) / 2, _⟩ : unitInterval) =
          ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩ from
          Subtype.ext (by change (1 + 0) / 2 = 1 / 2; norm_num),
        ite_eq_left (le_refl _),
        show clampLeft ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩ = 1 from
          Subtype.ext (by rw [clampLeft_val_of_le (le_refl _)]; norm_num),
        ← innerR_fiberMap 1, ← innerR_fiberMap 0, ← U.inner_map_map, p.compat, q.compat]
    · rw [ite_eq_right (by change ¬(1 + t.val) / 2 ≤ 1 / 2; linarith [lt_of_le_of_ne t.2.1 (Ne.symm ht0)]),
        clampRight_mid]

private lemma pushforwardOp_finset_sum {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul C(unitInterval, B)ᵐᵒᵖ E']
    [CStarModule C(unitInterval, B)ᵐᵒᵖ E'] [CompleteSpace E']
    (t : unitInterval) {k : ℕ} (f : Fin k → Adjointable C(unitInterval, B) E' E') :
    pushforwardOp (evalHom B t) (∑ i : Fin k, f i) =
      ∑ i : Fin k, pushforwardOp (evalHom B t) (f i) := by
  induction k with
  | zero => simp [pushforwardOp_zero]
  | succ k ih =>
    rw [Fin.sum_univ_succ, pushforwardOp_add, ih, Fin.sum_univ_succ]

/-- Gluing preserves compact operators: if `T₁ ∈ 𝒦(E₁)` and `T₂ ∈ 𝒦(E₂)` match at the gluing
fiber, then `glueOp T₁ T₂ hcompat ∈ 𝒦(Glue U)`. -/
lemma glueOp_mem_compact
    (T₁ : Adjointable C(unitInterval, B) E₁ E₁)
    (T₂ : Adjointable C(unitInterval, B) E₂ E₂)
    (hcompat : ∀ u, U (pushforwardOp (evalHom B 1) T₁ u) =
      pushforwardOp (evalHom B 0) T₂ (U u))
    (hT₁ : T₁ ∈ compactClosedStarIdeal C(unitInterval, B) E₁)
    (hT₂ : T₂ ∈ compactClosedStarIdeal C(unitInterval, B) E₂) :
    glueOp T₁ T₂ hcompat ∈ compactClosedStarIdeal C(unitInterval, B) (Glue U) := by
  rw [mem_compact_iff, Metric.mem_closure_iff]
  intro ε hε
  -- Step 1: approximate T₁ globally by finite-rank R₁ = ∑ θ_{x_i, y_i} with ‖T₁ - R₁‖ < ε/4.
  rw [mem_compact_iff, Metric.mem_closure_iff] at hT₁
  obtain ⟨R₁, hR₁, hdist₁⟩ := hT₁ (ε / 4) (by linarith)
  have hrep : ∀ R ∈ finiteRankSubmodule C(unitInterval, B) E₁,
      ∃ (m : ℕ) (x y : Fin m → E₁), R = ∑ i : Fin m, rankOne (B := C(unitInterval, B)) (x i) (y i) := by
    intro R hR
    refine Submodule.span_induction ?_ ⟨0, Fin.elim0, Fin.elim0, by simp⟩ ?_ ?_ hR
    · rintro _ ⟨x, y, rfl⟩; exact ⟨1, fun _ => x, fun _ => y, by simp⟩
    · rintro _ _ _ _ ⟨m₁, x₁, y₁, rfl⟩ ⟨m₂, x₂, y₂, rfl⟩
      refine ⟨m₁ + m₂,
        fun i => match finSumFinEquiv.symm i with | .inl j => x₁ j | .inr j => x₂ j,
        fun i => match finSumFinEquiv.symm i with | .inl j => y₁ j | .inr j => y₂ j, ?_⟩
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp
    · rintro c _ _ ⟨m, x, y, rfl⟩
      refine ⟨m, fun i => c • x i, y, ?_⟩
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => (rankOne_smul_left c _ _).symm
  obtain ⟨m₁, x₁, y₁, rfl⟩ := hrep R₁ hR₁
  choose x₁' hx₁' using fun i => fiberMap_surjective (B := B) (E := E₂) 0 (U (fiberMap (B := B) 1 (x₁ i)))
  choose y₁' hy₁' using fun i => fiberMap_surjective (B := B) (E := E₂) 0 (U (fiberMap (B := B) 1 (y₁ i)))
  let R : Adjointable C(unitInterval, B) (Glue U) (Glue U) :=
    ∑ i : Fin m₁, rankOne (B := C(unitInterval, B)) ⟨x₁ i, x₁' i, (hx₁' i).symm⟩ ⟨y₁ i, y₁' i, (hy₁' i).symm⟩
  let R₂ : Adjointable C(unitInterval, B) E₂ E₂ :=
    ∑ i : Fin m₁, rankOne (B := C(unitInterval, B)) (x₁' i) (y₁' i)
  have hR_fin : R ∈ finiteRankSubmodule C(unitInterval, B) (Glue U) :=
    (finiteRankSubmodule _ _).sum_mem fun i _ => rankOne_mem_finiteRank _ _
  have hD₁_norm : ‖T₁ - ∑ i : Fin m₁, rankOne (B := C(unitInterval, B)) (x₁ i) (y₁ i)‖ < ε / 4 := by
    simpa [dist_eq_norm] using hdist₁
  let D₁ := T₁ - ∑ i : Fin m₁, rankOne (B := C(unitInterval, B)) (x₁ i) (y₁ i)
  let D₂ := T₂ - R₂
  have hD₂_comp : D₂ ∈ compactClosedStarIdeal C(unitInterval, B) E₂ :=
    (compactClosedStarIdeal _ _).sub_mem hT₂
      (Finset.sum_induction _ (fun S => S ∈ compactClosedStarIdeal C(unitInterval, B) E₂)
        (fun _ _ ha hb => (compactClosedStarIdeal _ _).add_mem ha hb)
        (compactClosedStarIdeal _ _).zero_mem
        fun i _ => rankOne_mem_compact _ _)
  -- Step 2: approximate D₂ globally by finite-rank R₂' = ∑ θ_{a_j, b_j} with ‖D₂ - R₂'‖ < ε/4.
  rw [mem_compact_iff, Metric.mem_closure_iff] at hD₂_comp
  obtain ⟨R₂', hR₂', hdist₂⟩ := hD₂_comp (ε / 4) (by linarith)
  have hrep₂ : ∀ S ∈ finiteRankSubmodule C(unitInterval, B) E₂,
      ∃ (m : ℕ) (x y : Fin m → E₂), S = ∑ j : Fin m, rankOne (B := C(unitInterval, B)) (x j) (y j) := by
    intro S hS
    refine Submodule.span_induction ?_ ⟨0, Fin.elim0, Fin.elim0, by simp⟩ ?_ ?_ hS
    · rintro _ ⟨x, y, rfl⟩; exact ⟨1, fun _ => x, fun _ => y, by simp⟩
    · rintro _ _ _ _ ⟨m₁, x₁, y₁, rfl⟩ ⟨m₂, x₂, y₂, rfl⟩
      refine ⟨m₁ + m₂,
        fun i => match finSumFinEquiv.symm i with | .inl j => x₁ j | .inr j => x₂ j,
        fun i => match finSumFinEquiv.symm i with | .inl j => y₁ j | .inr j => y₂ j, ?_⟩
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp
    · rintro c _ _ ⟨m, x, y, rfl⟩
      refine ⟨m, fun i => c • x i, y, ?_⟩
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => (rankOne_smul_left c _ _).symm
  obtain ⟨m₂, a, b, rfl⟩ := hrep₂ R₂' hR₂'
  -- Step 3: ‖(R₂')_0‖ < ε/2, so by continuity of Gram norm, ∃ δ > 0 with ‖(R₂')_s‖ < ε/2 for s < δ.
  have hR₂'_fib0 : ‖∑ j : Fin m₂, rankOne (B := B) (fiberMap (B := B) 0 (a j)) (fiberMap (B := B) 0 (b j))‖ < ε / 2 := by
    have hD₂_fib0 : ‖pushforwardOp (evalHom B 0) D₂‖ < ε / 4 := by
      have heq : pushforwardOp (evalHom B 0) D₂ =
          (U.conjStarAlgEquiv (pushforwardOp (evalHom B 1) D₁)) :=
        Adjointable.ext fun v => by
          have hcomp : ∀ u, U (pushforwardOp (evalHom B 1) D₁ u) =
              pushforwardOp (evalHom B 0) D₂ (U u) := fun u => by
            rw [show D₁ = T₁ - ∑ i : Fin m₁, rankOne (B := C(unitInterval, B)) (x₁ i) (y₁ i) from rfl,
              show D₂ = T₂ - R₂ from rfl, pushforwardOp_sub, pushforwardOp_sub,
              Adjointable.sub_apply, Adjointable.sub_apply]
            rw [U.toAdjointable.map_sub, hcompat]; congr 1
            rw [pushforwardOp_finset_sum 1 (fun i => rankOne (B := C(unitInterval, B)) (x₁ i) (y₁ i)),
              show R₂ = ∑ i : Fin m₁, rankOne (B := C(unitInterval, B)) (x₁' i) (y₁' i) from rfl,
              pushforwardOp_finset_sum 0]
            simp only [pushforwardOp_eval_rankOne]
            rw [adjointable_finset_sum_apply, adjointable_finset_sum_apply]
            change U (∑ i : Fin m₁, rsmul (fiberMap (B := B) 1 (x₁ i))
              (innerR B (fiberMap (B := B) 1 (y₁ i)) u)) =
              ∑ i : Fin m₁, rsmul (fiberMap (B := B) 0 (x₁' i))
                (innerR B (fiberMap (B := B) 0 (y₁' i)) (U u))
            change U.toAdjointable.toLinearMap (∑ i : Fin m₁, rsmul (fiberMap (B := B) 1 (x₁ i))
              (innerR B (fiberMap (B := B) 1 (y₁ i)) u)) = _
            rw [map_sum U.toAdjointable.toLinearMap]
            refine Finset.sum_congr rfl fun i _ => ?_
            change U (rsmul (fiberMap (B := B) 1 (x₁ i)) (innerR B (fiberMap (B := B) 1 (y₁ i)) u)) = _
            rw [U.toAdjointable.map_rsmul, hx₁' i, hy₁' i, U.inner_map_map]
          exact (congrArg (pushforwardOp (evalHom B 0) D₂) (U.right_inv v)).symm.trans (hcomp (U.symm v)).symm
      rw [heq]
      have hnorm_conj : ∀ S : Adjointable B (Pushforward C(unitInterval, B) B E₁ (evalHom B 1))
          (Pushforward C(unitInterval, B) B E₁ (evalHom B 1)),
          ‖U.conjStarAlgEquiv S‖ = ‖S‖ := fun S => by
        refine le_antisymm ?_ ?_
        · refine (Adjointable.norm_le_iff (norm_nonneg S)).mpr fun v => ?_
          change ‖U (S (U.symm v))‖ ≤ ‖S‖ * ‖v‖
          rw [U.norm_map]
          exact (Adjointable.opNorm_apply_le S (U.symm v)).trans_eq (by rw [U.symm.norm_map])
        · refine (Adjointable.norm_le_iff (norm_nonneg (U.conjStarAlgEquiv S))).mpr fun u => ?_
          have h1 : ‖S u‖ = ‖U.conjStarAlgEquiv S (U u)‖ := by
            change ‖S u‖ = ‖U (S (U.symm (U u)))‖
            rw [U.left_inv, U.norm_map]
          rw [h1]
          exact (Adjointable.opNorm_apply_le (U.conjStarAlgEquiv S) (U u)).trans_eq (by rw [U.norm_map])
      rw [hnorm_conj]
      exact (norm_pushforwardOp_le _ D₁).trans_lt hD₁_norm
    have hdiff_fib0 : ‖pushforwardOp (evalHom B 0) (D₂ - ∑ j : Fin m₂, rankOne (B := C(unitInterval, B)) (a j) (b j))‖ < ε / 4 :=
      (norm_pushforwardOp_le _ _).trans_lt (by simpa [dist_eq_norm] using hdist₂)
    have hpop_sum2 : pushforwardOp (evalHom B 0) (∑ j : Fin m₂, rankOne (B := C(unitInterval, B)) (a j) (b j)) =
        ∑ j : Fin m₂, rankOne (B := B) (fiberMap (B := B) 0 (a j)) (fiberMap (B := B) 0 (b j)) := by
      have hsum : ∀ {k : ℕ} (f : Fin k → Adjointable C(unitInterval, B) E₂ E₂),
          pushforwardOp (evalHom B 0) (∑ j : Fin k, f j) = ∑ j : Fin k, pushforwardOp (evalHom B 0) (f j) := by
        intro k f
        induction k with
        | zero => simp [pushforwardOp_zero]
        | succ k ih => rw [Fin.sum_univ_succ, pushforwardOp_add, ih, Fin.sum_univ_succ]
      rw [hsum]
      exact Finset.sum_congr rfl fun j _ => pushforwardOp_eval_rankOne 0 (a j) (b j)
    calc ‖∑ j : Fin m₂, rankOne (B := B) (fiberMap (B := B) 0 (a j)) (fiberMap (B := B) 0 (b j))‖
        = ‖pushforwardOp (evalHom B 0) (∑ j : Fin m₂, rankOne (B := C(unitInterval, B)) (a j) (b j))‖ := by
          rw [hpop_sum2]
      _ = ‖pushforwardOp (evalHom B 0) D₂ -
          pushforwardOp (evalHom B 0) (D₂ - ∑ j : Fin m₂, rankOne (B := C(unitInterval, B)) (a j) (b j))‖ := by
          rw [pushforwardOp_sub (evalHom B 0) D₂]; congr 1; abel
      _ ≤ ‖pushforwardOp (evalHom B 0) D₂‖ +
          ‖pushforwardOp (evalHom B 0) (D₂ - ∑ j : Fin m₂, rankOne (B := C(unitInterval, B)) (a j) (b j))‖ :=
          norm_sub_le _ _
      _ < ε / 4 + ε / 4 := add_lt_add hD₂_fib0 hdiff_fib0
      _ = ε / 2 := by ring
  have hcont_g := continuous_norm_fiber_finiteRank (B := B) a b
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousAt_iff.mp (hcont_g.continuousAt (x := 0))
    (ε / 2 - ‖∑ j : Fin m₂, rankOne (B := B) (fiberMap (B := B) 0 (a j)) (fiberMap (B := B) 0 (b j))‖)
    (by linarith)
  let η : C(unitInterval, ℝ) :=
    ⟨fun s => min 1 (max 0 (s.val / δ)),
      continuous_const.min (continuous_const.max (continuous_subtype_val.div_const δ))⟩
  let sqrtη : C(unitInterval, ℝ) := ⟨fun s => √(η s), Real.continuous_sqrt.comp η.continuous⟩
  have hη_mem : ∀ s, 0 ≤ η s ∧ η s ≤ 1 := fun s =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hη0 : η 0 = 0 := by simp [η]
  have hη1 : ∀ s : unitInterval, δ ≤ s.val → η s = 1 := fun s hs => by
    have : 1 ≤ s.val / δ := (one_le_div hδ).mpr hs
    simp [η, max_eq_right (le_trans zero_le_one this), min_eq_left this]
  let S : Adjointable C(unitInterval, B) (Glue U) (Glue U) :=
    ∑ j : Fin m₂, rankOne (B := C(unitInterval, B))
      ⟨0, realPathSmul (B := B) sqrtη (a j), by
        rw [map_zero, U.toAdjointable.map_zero]
        exact (norm_eq_zero.mp (by
          rw [norm_fiberMap, innerR_realPathSmul_left, innerR_realPathSmul_right]
          simp [sqrtη, hη0])).symm⟩
      ⟨0, realPathSmul (B := B) sqrtη (b j), by
        rw [map_zero, U.toAdjointable.map_zero]
        exact (norm_eq_zero.mp (by
          rw [norm_fiberMap, innerR_realPathSmul_left, innerR_realPathSmul_right]
          simp [sqrtη, hη0])).symm⟩
  refine ⟨R + S, (finiteRankSubmodule _ _).add_mem hR_fin
    ((finiteRankSubmodule _ _).sum_mem fun j _ => rankOne_mem_finiteRank _ _), ?_⟩
  rw [dist_eq_norm]
  have hle : ‖glueOp T₁ T₂ hcompat - (R + S)‖ ≤ 3 * ε / 4 := by
    refine (Adjointable.norm_le_iff (by linarith only [hε])).mpr fun p => ?_
    change max ‖((glueOp T₁ T₂ hcompat - (R + S)) p).fst‖
      ‖((glueOp T₁ T₂ hcompat - (R + S)) p).snd‖ ≤ (3 * ε / 4) * ‖p‖
    refine max_le ?_ ?_
    · -- On first half: equals D₁ p.fst
      have hfst : ((glueOp T₁ T₂ hcompat - (R + S)) p).fst = D₁ p.fst := by
        change T₁ p.fst - ((R p).fst + (S p).fst) = D₁ p.fst
        have hS0 : (S p).fst = 0 := by
          dsimp only [S]
          rw [adjointable_finset_sum_apply]
          have : ∀ (I : Finset (Fin m₂)), (∑ j ∈ I, rankOne (B := C(unitInterval, B))
              (⟨0, realPathSmul (B := B) sqrtη (a j), by
                rw [map_zero, U.toAdjointable.map_zero]
                exact (norm_eq_zero.mp (by
                  rw [norm_fiberMap, innerR_realPathSmul_left, innerR_realPathSmul_right]
                  simp [sqrtη, hη0])).symm⟩ : Glue U)
              ⟨0, realPathSmul (B := B) sqrtη (b j), by
                rw [map_zero, U.toAdjointable.map_zero]
                exact (norm_eq_zero.mp (by
                  rw [norm_fiberMap, innerR_realPathSmul_left, innerR_realPathSmul_right]
                  simp [sqrtη, hη0])).symm⟩ p).fst = 0 := fun I => by
            classical
            induction I using Finset.induction_on with
            | empty => rfl
            | insert k I hk ih =>
              rw [Finset.sum_insert hk]; change rsmul (0 : E₁) _ + _ = 0
              rw [rsmul_zero_left, zero_add, ih]
          exact this Finset.univ
        have hRfst : (R p).fst = (∑ i : Fin m₁, rankOne (B := C(unitInterval, B)) (x₁ i) (y₁ i)) p.fst := by
          dsimp only [R]
          rw [adjointable_finset_sum_apply, adjointable_finset_sum_apply]
          have : ∀ I : Finset (Fin m₁),
              (∑ i ∈ I, (rankOne (B := C(unitInterval, B))
                (⟨x₁ i, x₁' i, (hx₁' i).symm⟩ : Glue U) ⟨y₁ i, y₁' i, (hy₁' i).symm⟩) p).fst =
              ∑ i ∈ I, rsmul (x₁ i) (innerR C(unitInterval, B) (y₁ i) p.fst) := fun I => by
            classical
            induction I using Finset.induction_on with
            | empty => rfl
            | insert k I hk ih =>
              rw [Finset.sum_insert hk, Finset.sum_insert hk]
              change rsmul (x₁ k) (leftHalf (innerR C(unitInterval, B) _ p)) + _ = _
              rw [ih, leftHalf_innerR_glue]
          exact this Finset.univ
        rw [hS0, add_zero, hRfst]; rfl
      rw [hfst]
      calc ‖D₁ p.fst‖ ≤ ‖D₁‖ * ‖p.fst‖ := Adjointable.opNorm_apply_le _ _
        _ ≤ (ε / 4) * ‖p‖ := mul_le_mul hD₁_norm.le (le_max_left _ _) (norm_nonneg _) (by linarith only [hε])
        _ ≤ (3 * ε / 4) * ‖p‖ := mul_le_mul_of_nonneg_right (by linarith only [hε]) (norm_nonneg p)
    · -- On second half: equals (D₂ - η • R₂') p.snd = (D₂ - R₂') p.snd + (1 - η) • R₂' p.snd
      have hsnd : ‖((glueOp T₁ T₂ hcompat - (R + S)) p).snd‖ ≤ (3 * ε / 4) * ‖p.snd‖ := by
        let R₂' : Adjointable C(unitInterval, B) E₂ E₂ :=
          ∑ j : Fin m₂, rankOne (B := C(unitInterval, B)) (a j) (b j)
        let S₂ : Adjointable C(unitInterval, B) E₂ E₂ :=
          ∑ j : Fin m₂, rankOne (B := C(unitInterval, B))
            (realPathSmul (B := B) sqrtη (a j)) (realPathSmul (B := B) sqrtη (b j))
        have hdecomp : ((glueOp T₁ T₂ hcompat - (R + S)) p).snd =
            (D₂ - R₂') p.snd + (R₂' - S₂) p.snd := by
          change T₂ p.snd - ((R p).snd + (S p).snd) = (T₂ - R₂) p.snd - R₂' p.snd + (R₂' p.snd - S₂ p.snd)
          have hR_snd : (R p).snd = R₂ p.snd := by
            dsimp only [R, R₂]
            rw [adjointable_finset_sum_apply, adjointable_finset_sum_apply]
            have : ∀ I : Finset (Fin m₁),
                (∑ i ∈ I, (rankOne (B := C(unitInterval, B))
                  (⟨x₁ i, x₁' i, (hx₁' i).symm⟩ : Glue U) ⟨y₁ i, y₁' i, (hy₁' i).symm⟩) p).snd =
                ∑ i ∈ I, rsmul (x₁' i) (innerR C(unitInterval, B) (y₁' i) p.snd) := fun I => by
              classical
              induction I using Finset.induction_on with
              | empty => rfl
              | insert k I hk ih =>
                rw [Finset.sum_insert hk, Finset.sum_insert hk]
                change rsmul (x₁' k) (rightHalf (innerR C(unitInterval, B) _ p)) + _ = _
                rw [ih, rightHalf_innerR_glue]
            exact this Finset.univ
          have hS_snd : (S p).snd = S₂ p.snd := by
            dsimp only [S, S₂]
            rw [adjointable_finset_sum_apply, adjointable_finset_sum_apply]
            have : ∀ I : Finset (Fin m₂),
                (∑ j ∈ I, (rankOne (B := C(unitInterval, B))
                  (⟨0, realPathSmul (B := B) sqrtη (a j), by
                    rw [map_zero, U.toAdjointable.map_zero]
                    exact (norm_eq_zero.mp (by
                      rw [norm_fiberMap, innerR_realPathSmul_left, innerR_realPathSmul_right]
                      simp [sqrtη, hη0])).symm⟩ : Glue U)
                  ⟨0, realPathSmul (B := B) sqrtη (b j), by
                    rw [map_zero, U.toAdjointable.map_zero]
                    exact (norm_eq_zero.mp (by
                      rw [norm_fiberMap, innerR_realPathSmul_left, innerR_realPathSmul_right]
                      simp [sqrtη, hη0])).symm⟩) p).snd =
                ∑ j ∈ I, rsmul (realPathSmul (B := B) sqrtη (a j))
                  (innerR C(unitInterval, B) (realPathSmul (B := B) sqrtη (b j)) p.snd) := fun I => by
              classical
              induction I using Finset.induction_on with
              | empty => rfl
              | insert k I hk ih =>
                rw [Finset.sum_insert hk, Finset.sum_insert hk]
                change rsmul (realPathSmul (B := B) sqrtη (a k)) (rightHalf (innerR C(unitInterval, B) _ p)) + _ = _
                rw [ih, rightHalf_innerR_glue]
            exact this Finset.univ
          rw [hR_snd, hS_snd]
          change T₂ p.snd - (R₂ p.snd + S₂ p.snd) = T₂ p.snd - R₂ p.snd - R₂' p.snd + (R₂' p.snd - S₂ p.snd)
          abel
        rw [hdecomp]
        have h1 : ‖(D₂ - R₂') p.snd‖ ≤ (ε / 4) * ‖p.snd‖ :=
          (Adjointable.opNorm_apply_le (D₂ - R₂') p.snd).trans
            (mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using hdist₂.le) (norm_nonneg _))
        have h2 : ‖(R₂' - S₂) p.snd‖ ≤ (ε / 2) * ‖p.snd‖ := by
          have hsq : ‖(R₂' - S₂) p.snd‖ ^ 2 ≤ ((ε / 2) * ‖p.snd‖) ^ 2 := by
            rw [norm_sq_eq_norm_innerR_self (B := C(unitInterval, B))]
            refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
            have hfib : fiberMap (B := B) s ((R₂' - S₂) p.snd) =
                (1 - η s : ℝ) • ((∑ j : Fin m₂, rankOne (B := B) (fiberMap (B := B) s (a j))
                  (fiberMap (B := B) s (b j))) (fiberMap (B := B) s p.snd)) := by
              have hfib_real : ∀ z : E₂,
                  fiberMap (B := B) s (realPathSmul (B := B) sqrtη z) =
                    (sqrtη s : ℝ) • fiberMap (B := B) s z := fun z => by
                refine sub_eq_zero.mp ((innerR_self_eq_zero_iff (B := B) _).mp ?_)
                simp only [innerR_sub_left, innerR_sub_right, innerR_fiberMap,
                  innerR_realPathSmul_left, innerR_realPathSmul_right,
                  innerR_smul_left, innerR_smul_right, ← Complex.coe_smul,
                  smul_smul]
                simp [sub_self]
              have hfib_R : fiberMap (B := B) s (R₂' p.snd) =
                  (∑ j : Fin m₂, rankOne (B := B) (fiberMap (B := B) s (a j))
                    (fiberMap (B := B) s (b j))) (fiberMap (B := B) s p.snd) := by
                rw [adjointable_finset_sum_apply, adjointable_finset_sum_apply]
                change fiberMap (B := B) s (∑ j : Fin m₂, rsmul (a j) (innerR C(unitInterval, B) (b j) p.snd)) =
                  ∑ j : Fin m₂, rsmul (fiberMap (B := B) s (a j))
                    (innerR B (fiberMap (B := B) s (b j)) (fiberMap (B := B) s p.snd))
                rw [map_sum]
                exact Finset.sum_congr rfl fun j _ => by rw [fiberMap_rsmul, innerR_fiberMap]
              have hfib_S : fiberMap (B := B) s (S₂ p.snd) =
                  (η s : ℝ) • ((∑ j : Fin m₂, rankOne (B := B) (fiberMap (B := B) s (a j))
                    (fiberMap (B := B) s (b j))) (fiberMap (B := B) s p.snd)) := by
                rw [adjointable_finset_sum_apply, adjointable_finset_sum_apply]
                change fiberMap (B := B) s (∑ j : Fin m₂, rsmul (realPathSmul sqrtη (a j))
                    (innerR C(unitInterval, B) (realPathSmul sqrtη (b j)) p.snd)) =
                  (η s : ℝ) • ∑ j : Fin m₂, rsmul (fiberMap (B := B) s (a j))
                    (innerR B (fiberMap (B := B) s (b j)) (fiberMap (B := B) s p.snd))
                rw [map_sum, Finset.smul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [fiberMap_rsmul, hfib_real, innerR_realPathSmul_left, innerR_fiberMap]
                dsimp only [sqrtη, ContinuousMap.coe_mk]
                change rsmul (√(η s) • fiberMap (B := B) s (a j))
                    (√(η s) • innerR C(unitInterval, B) (b j) p.snd s) =
                  (η s : ℝ) • rsmul (fiberMap (B := B) s (a j))
                    (innerR C(unitInterval, B) (b j) p.snd s)
                rw [← Complex.coe_smul (√(η s)), ← Complex.coe_smul (√(η s)),
                  rsmul_smul_left, rsmul_smul_right, smul_smul,
                  ← Complex.ofReal_mul, Real.mul_self_sqrt (hη_mem s).1, Complex.coe_smul]
              change fiberMap (B := B) s (R₂' p.snd - S₂ p.snd) = _
              rw [map_sub, hfib_R, hfib_S, sub_smul, one_smul]
            have hnorm_eq : ‖innerR C(unitInterval, B) ((R₂' - S₂) p.snd) ((R₂' - S₂) p.snd) s‖ =
                ‖fiberMap (B := B) s ((R₂' - S₂) p.snd)‖ ^ 2 := by
              rw [norm_fiberMap, Real.sq_sqrt (norm_nonneg _)]
            rw [hnorm_eq, hfib, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hη_mem s).2)]
            have hpt : (1 - η s) * ‖(∑ j : Fin m₂, rankOne (B := B) (fiberMap (B := B) s (a j))
                (fiberMap (B := B) s (b j))) (fiberMap (B := B) s p.snd)‖ ≤ (ε / 2) * ‖p.snd‖ := by
              by_cases hs : δ ≤ s.val
              · rw [hη1 s hs, sub_self, zero_mul]; positivity
              · have hdist : dist s (0 : unitInterval) < δ := by
                  simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg s.2.1] using lt_of_not_ge hs
                have hbd := hδ_bd hdist
                rw [Real.dist_eq] at hbd
                have hnorm_lt : ‖∑ j : Fin m₂, rankOne (B := B) (fiberMap (B := B) s (a j))
                    (fiberMap (B := B) s (b j))‖ ≤ ε / 2 := by
                  linarith [(abs_lt.mp hbd).2]
                calc (1 - η s) * ‖(∑ j : Fin m₂, rankOne (B := B) (fiberMap (B := B) s (a j))
                      (fiberMap (B := B) s (b j))) (fiberMap (B := B) s p.snd)‖
                    ≤ 1 * ‖(∑ j : Fin m₂, rankOne (B := B) (fiberMap (B := B) s (a j))
                      (fiberMap (B := B) s (b j))) (fiberMap (B := B) s p.snd)‖ :=
                      mul_le_mul_of_nonneg_right (by linarith [(hη_mem s).1]) (norm_nonneg _)
                  _ = ‖(∑ j : Fin m₂, rankOne (B := B) (fiberMap (B := B) s (a j))
                      (fiberMap (B := B) s (b j))) (fiberMap (B := B) s p.snd)‖ := one_mul _
                  _ ≤ ‖∑ j : Fin m₂, rankOne (B := B) (fiberMap (B := B) s (a j))
                      (fiberMap (B := B) s (b j))‖ * ‖fiberMap (B := B) s p.snd‖ :=
                      Adjointable.opNorm_apply_le _ _
                  _ ≤ (ε / 2) * ‖p.snd‖ :=
                      mul_le_mul hnorm_lt (norm_fiberMap_le s p.snd) (norm_nonneg _) (by linarith only [hε])
            exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (hη_mem s).2) (norm_nonneg _)) hpt 2
          exact le_of_sq_le_sq hsq (mul_nonneg (by linarith only [hε]) (norm_nonneg _))
        calc ‖(D₂ - R₂') p.snd + (R₂' - S₂) p.snd‖
            ≤ ‖(D₂ - R₂') p.snd‖ + ‖(R₂' - S₂) p.snd‖ := norm_add_le _ _
          _ ≤ (ε / 4) * ‖p.snd‖ + (ε / 2) * ‖p.snd‖ := add_le_add h1 h2
          _ = (3 * ε / 4) * ‖p.snd‖ := by rw [← add_mul]; congr 1; ring
      exact hsnd.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith only [hε]))
  linarith only [hle, hε]

end Glue

end FiberAndGlue

end TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory

