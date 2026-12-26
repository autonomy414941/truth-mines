module

public import DirectSCC.Flow.Contraction

/-! # Disjoint geometric progressions of contractions -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open MeasureTheory ManifoldDivergence
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
local notation "X" => EuclideanSpace ℝ (Fin 4)
local notation "I₀" => 𝓘(ℝ,X)
namespace Geometry
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace X M] [IsManifold I₀ ∞ M]
  [MeasurableSpace M] [BorelSpace M] (g : Geometry X M)
variable {c d : OpenPartialHomeomorph M X} {s : Set M} {ν : Measure M}

variable [SecondCountableTopology M] {p : M} {P Q : Set M} {a L W : ℝ}

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
lemma slices_apart (h : g.GH)
    (hl : ∀ q ∈ Q, L ≤ g.dist p q) (hw : ∀ x ∈ Q, ∀ y ∈ Q, g.dist x y ≤ W)
    (hw0 : 0 < L+W) (ha : a ∈ Ioo (0:ℝ) 1) (hsep : a * (L+W) < L) :
    Pairwise fun i j : ℕ => Disjoint (g.slice p Q (a^i)) (g.slice p Q (a^j)) := by
  have ha' (i : ℕ) : a ^ i ∈ Ioc (0:ℝ) 1 :=
    ⟨pow_pos ha.1 _,pow_le_one₀ ha.1.le ha.2.le⟩
  have hp (i j : ℕ) (hij : i < j) :
      Disjoint (g.slice p Q (a^j)) (g.slice p Q (a^i)) := by
    have h1 : a ^ j ≤ a ^ i * a :=
      (pow_le_pow_of_le_one ha.1.le ha.2.le (show i+1 ≤ j from hij)).trans_eq (pow_succ _ _)
    have h2 : a^j < a^i := h1.trans_lt (mul_lt_of_lt_one_right (ha' i).1 ha.2)
    apply g.slices_disjoint h hl hw (ha' j) (ha' i) h2
    apply (mul_le_mul_of_nonneg_right h1 hw0.le).trans_lt
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left hsep (ha' i).1
  intro i j hne
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact (hp i j lt).symm
  · exact hp j i gt

lemma packing (hν : g.IsVolume ν) (hv : g.RicciFlat) (h : g.GH)
    (hq : IsClosed Q) (hl0 : 0 < L) (hw0 : 0 ≤ W)
    (hl : ∀ q ∈ Q, L ≤ g.dist p q) (hw : ∀ x ∈ Q, ∀ y ∈ Q, g.dist x y ≤ W)
    (hi : ∀ s ∈ Ioc (0:ℝ) 1, g.slice p Q s ⊆ P)
    (ha : a ∈ Ioo (0:ℝ) 1) (hsep : a * (L+W) < L) :
    ν Q ≤ ENNReal.ofReal (1 - a ^ 4) * ν P := by
  have hp : ∀ q ∈ Q, 0 < g.dist p q := fun q hq => hl0.trans_le (hl q hq)
  let b := ENNReal.ofReal (a ^ 4)
  have hb : b < 1 := ENNReal.ofReal_lt_one.mpr
    (pow_lt_one₀ ha.1.le ha.2 (by decide))
  have ha' (i : ℕ) : a ^ i ∈ Ioc (0:ℝ) 1 :=
    ⟨pow_pos ha.1 _,pow_le_one₀ ha.1.le ha.2.le⟩
  have hd := g.slices_apart h hl hw (add_pos_of_pos_of_nonneg hl0 hw0) ha hsep
  have hm (i : ℕ) : MeasurableSet (g.slice p Q (a ^ i)) :=
    measurable_sigma (g.slice_compact h p hq (Ioc_subset_Icc_self (ha' i)))
  have h1 : (1-b)⁻¹ * ν Q ≤ ν P := by
    rw [← ENNReal.tsum_geometric,← ENNReal.tsum_mul_right]
    refine le_trans ?_ (measure_mono (iUnion_subset (fun i => hi _ (ha' i))))
    rw [measure_iUnion hd hm]
    apply ENNReal.tsum_le_tsum
    intro i
    have e : b ^ i = ENNReal.ofReal ((a^i)^4) := by
      unfold b
      rw [← ENNReal.ofReal_pow (pow_nonneg ha.1.le 4),←pow_mul,←pow_mul,Nat.mul_comm]
    rw [e]
    exact g.contraction hν hv h hq hp (ha' i)
  have h2 := mul_le_mul_right h1 (1-b)
  rw [←mul_assoc,ENNReal.mul_inv_cancel (tsub_pos_of_lt hb).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),one_mul] at h2
  rw [ENNReal.ofReal_sub _ (pow_nonneg ha.1.le _),ENNReal.ofReal_one]
  exact h2

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
