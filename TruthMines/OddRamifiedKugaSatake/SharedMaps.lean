module

public import TruthMines.OddRamifiedKugaSatake.PairCoefficients

/-!
# Common rational Hodge maps on the even algebra

The two square-root isometries use the same rational coefficient
maps on the right input of the standard tensor. This holds on all
even products and not only on generators.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]


namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

theorem Twin.extend {s : ℝ} {n : ℚ} (hn : s ^ 2 = n)
    (g g' : (realForm q).IsometryEquiv (realForm r))
    (h : ∀ v w : V, Twin s r
      ((even.ι (realForm r)).bilin (g (inc v)) (g (inc w)))
      ((even.ι (realForm r)).bilin (g' (inc v)) (g' (inc w))))
    (c : even q) :
    Twin s r (Spin.evenEquiv g (realize q c)) (Spin.evenEquiv g' (realize q c)) := by
  obtain ⟨c, hc⟩ := c
  change c ∈ evenOdd q 0 at hc
  induction c, hc using even_induction with
  | algebraMap a =>
    change Twin s r (Spin.evenEquiv g (realize q (algebraMap ℚ (even q) a)))
      (Spin.evenEquiv g' (realize q (algebraMap ℚ (even q) a)))
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ ℝ, AlgEquiv.commutes,
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply ℚ ℝ, ← (realize r).commutes]
    exact Twin.diagonal _
  | add x y hx hy ihx ihy =>
    let X : even q := ⟨x, hx⟩
    let Y : even q := ⟨y, hy⟩
    change Twin s r (Spin.evenEquiv g (realize q (X + Y)))
      (Spin.evenEquiv g' (realize q (X + Y)))
    rw [map_add, map_add, map_add]
    exact ihx.add ihy
  | ι_mul_ι_mul x y z hz ih =>
    let Z : even q := ⟨z, hz⟩
    let p := (even.ι q).bilin x y
    change Twin s r (Spin.evenEquiv g (realize q (p * Z)))
      (Spin.evenEquiv g' (realize q (p * Z)))
    unfold p
    rw [map_mul, map_mul, map_mul, realize_pair, Spin.evenEquiv_ι, Spin.evenEquiv_ι]
    exact Twin.mul hn (h x y) ih

variable {A : Module.End ℚ V}

namespace Quadratic

variable [FiniteDimensional ℚ V] (D : Quadratic A) (hp : P.NegativeComplement)
  (h : Frame.Compares (realForm r) (realForm q) (A.baseChange ℝ))

theorem common_maps (B : P.Aligned T) (ht : T.NegativeComplement) :
    ∃ F G : HodgeHom P T, ∀ c : even q,
      Spin.evenEquiv (D.iso hp h D.delta_sq) (realize q c) =
        realize r (F.rational c) + D.delta • realize r (G.rational c) ∧
      Spin.evenEquiv (D.iso hp h D.neg_sq) (realize q c) =
        realize r (F.rational c) - D.delta • realize r (G.rational c) :=
  lift_pair D.delta_pos.ne' P T
    (Spin.evenEquiv (D.iso hp h D.delta_sq)).toLinearMap
    (Spin.evenEquiv (D.iso hp h D.neg_sq)).toLinearMap
    (D.intertwines hp h D.delta_sq B ht) (D.intertwines hp h D.neg_sq B ht)
    (Twin.extend D.delta_sq _ _ (D.pair_twin hp h))

end Quadratic

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
