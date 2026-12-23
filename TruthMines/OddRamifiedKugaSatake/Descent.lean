module

public import TruthMines.OddRamifiedKugaSatake.Coefficients
public import TruthMines.OddRamifiedKugaSatake.HodgeHom

/-!
# Descent on the entire even Clifford algebra

The pair calculation extends by even induction. The two isometries
give the same image of the ordered period frame. Thus both rational
coefficients of their Clifford maps are Hodge morphisms.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM
open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
  [IsScalarTower ℚ (E ℚ) V]

variable {q r : QuadraticForm ℚ V} {P H N M : ℚ}

/-- Conjugate real isometries give conjugate values on every rational
even Clifford element. -/
theorem expand_even (g g' : (realForm q).IsometryEquiv (realForm r))
    (w : Weights P H N) (v : Weights P H M) (h : M = -N)
    (hg : ∀ x, g x = scale V w x) (hg' : ∀ x, g' x = scale V v x)
    (c : even q) :
    Expansion r (Spin.evenEquiv g (realize q c)) (Spin.evenEquiv g' (realize q c)) := by
  subst M
  obtain ⟨c, hc⟩ := c
  change c ∈ evenOdd q 0 at hc
  induction c, hc using even_induction with
  | algebraMap a =>
    change Expansion r (Spin.evenEquiv g (realize q (algebraMap ℚ (even q) a)))
      (Spin.evenEquiv g' (realize q (algebraMap ℚ (even q) a)))
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ ℝ, AlgEquiv.commutes,
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply ℚ ℝ, ← (realize r).commutes]
    exact Expansion.diagonal _
  | add x y hx hy ihx ihy =>
    let X : even q := ⟨x, hx⟩
    let Y : even q := ⟨y, hy⟩
    change Expansion r (Spin.evenEquiv g (realize q (X + Y)))
      (Spin.evenEquiv g' (realize q (X + Y)))
    rw [map_add, map_add, map_add]
    exact ihx.add ihy
  | ι_mul_ι_mul x y z hz ih =>
    let Z : even q := ⟨z, hz⟩
    let p := (even.ι q).bilin x y
    change Expansion r (Spin.evenEquiv g (realize q (p * Z)))
      (Spin.evenEquiv g' (realize q (p * Z)))
    unfold p
    rw [map_mul, map_mul, map_mul, realize_pair, Spin.evenEquiv_ι, Spin.evenEquiv_ι,
      hg, hg, hg', hg']
    exact (expand_pair w v r x y).mul ih

/-- Rational Hodge maps in the two coefficients. -/
theorem hodge_expansion (D : Frame (realForm q)) (T : Frame (realForm r))
    (g g' : (realForm q).IsometryEquiv (realForm r))
    (w : Weights P H N) (v : Weights P H M) (h : M = -N)
    (hg : ∀ x, g x = scale V w x) (hg' : ∀ x, g' x = scale V v x)
    (hx : g D.x = T.x) (hy : g D.y = T.y) (hx' : g' D.x = T.x) (hy' : g' D.y = T.y) :
    ∃ F G : HodgeHom D T, ∀ c : even q,
      Spin.evenEquiv g (realize q c) =
        realize r (F.rational c) + s • realize r (G.rational c) ∧
      Spin.evenEquiv g' (realize q c) =
        realize r (F.rational c) - s • realize r (G.rational c) :=
  HodgeHom.extract D T (Spin.evenEquiv g).toLinearMap (Spin.evenEquiv g').toLinearMap
    (D.J_match T g hx hy) (D.J_match T g' hx' hy') (expand_even g g' w v h hg hg')

/-- A K3-type oriented frame in the distinguished eigenspace of the
real multiplication action. -/
structure Period (Q : QuadraticForm (E ℚ) V) extends Frame (realForm (original Q)) where
  fixedX : action V x = s • x
  fixedY : action V y = s • y

namespace Period

variable {Q : QuadraticForm (E ℚ) V}

/-- The same oriented plane, with an orthonormal basis for the changed form. -/
def target (D : Period Q) : Frame (realForm (changed Q)) :=
  D.toFrame.push (normalize Q Weights.principal)

theorem conjugate_x (D : Period Q) :
    normalize Q Weights.principal.conjugate D.x = D.target.x :=
  scale_conjugate Weights.principal D.fixedX

theorem conjugate_y (D : Period Q) :
    normalize Q Weights.principal.conjugate D.y = D.target.y :=
  scale_conjugate Weights.principal D.fixedY

end Period

end KS

end TruthMines.OddRamifiedKugaSatake
