module

public import TruthMines.OddRamifiedKugaSatake.SharedMaps
public import TruthMines.OddRamifiedKugaSatake.OneTerm

/-!
# Two fixed-input terms for every quadratic twist

Two real comparison maps have a common pair of rational input maps.
Their right corrections can be taken into the output maps before
taking coefficients. Combining the two signs therefore uses only two
compositions on the original unmodified vector input.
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

def plusHom (F G : HodgeHom P T) : HodgeHom P T where
  rational := F.rational + G.rational
  realMap := F.realMap + G.realMap
  agrees c := by rw [LinearMap.add_apply, LinearMap.add_apply, map_add, F.agrees, G.agrees]
  intertwines c := by
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, F.intertwines, G.intertwines]

theorem collect_one (g : (realForm q).IsometryEquiv (realForm r))
    (m : Matches P T (Spin.evenEquiv g)) (F H : HodgeHom P T) (a t : ℝ)
    (hf : ∀ c, Spin.evenEquiv g (realize q c) =
      realize r (F.rational c) + a • realize r (H.rational c))
    (ψ : Coeff) (e : V) {d : V} (hd : r d ≠ 0) :
    ∃ L M : HodgeHom T P, ∀ x c,
      project q ψ (Spin.kappa (realForm q) (inc e) (t • g.symm (inc x)) (realize q c)) =
        L.rational (Spin.kappa r d x (F.rational c)) +
        M.rational (Spin.kappa r d x (H.rational c)) := by
  let z := Spin.correction g (inc e) (inc d)
  have hr : realForm r (inc d) ≠ 0 := by rw [realForm_inc]; exact_mod_cast hd
  refine ⟨m.symm.afterRight ψ t z, m.symm.afterRight ψ (t * a) z, fun x c => ?_⟩
  rw [Spin.transport g _ _ (inc d) hr, map_smul g, QuadraticMap.IsometryEquiv.apply_symm_apply,
    hf, map_smul (Spin.kappa _ _), LinearMap.smul_apply,
    map_add (Spin.kappa _ _ _), map_smul (Spin.kappa _ _ _), smul_add, smul_smul, add_mul,
    smul_mul_assoc, smul_mul_assoc, map_add, map_smul, map_smul, map_add,
    ← realize_kappa, ← realize_kappa]
  rfl

/-- A decomposition with two genuine rational Hodge morphisms on
each of the two weight-one factors. -/
def TwoTerms (P : Frame (realForm q)) (T : Frame (realForm r)) (e d : V) : Prop :=
  ∃ F H : HodgeHom P T, ∃ L M : HodgeHom T P, ∀ x c,
    Spin.kappa q e x c = L.rational (Spin.kappa r d x (F.rational c)) +
      M.rational (Spin.kappa r d x (H.rational c))

variable {A : Module.End ℚ V}

namespace Quadratic

variable [FiniteDimensional ℚ V] (D : Quadratic A) (hp : P.NegativeComplement)
  (h : Frame.Compares (realForm r) (realForm q) (A.baseChange ℝ))

include D hp h

theorem two_terms (B : P.Aligned T) (ht : T.NegativeComplement) (e : V)
    {d : V} (hd : r d ≠ 0) : TwoTerms P T e d := by
  obtain ⟨F, H, hf⟩ := D.common_maps hp h B ht
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨L, M, h₁⟩ := collect_one _ (D.matching hp h D.delta_sq B ht) F H D.delta
    (D.scale D.delta / 2) (fun c => (hf c).1) ψ e hd
  obtain ⟨L', M', h₂⟩ := collect_one _ (D.matching hp h D.neg_sq B ht) F H (-D.delta)
    (D.scale (-D.delta) / 2) (fun c => by rw [(hf c).2, neg_smul, sub_eq_add_neg]) ψ e hd
  refine ⟨F, H, plusHom L L', plusHom M M', fun x c => ?_⟩
  have he := congrArg (fun v => project q ψ (Spin.kappa (realForm q) (inc e) v (realize q c)))
    (D.recover_vector hp h (inc x))
  rw [map_add (Spin.kappa _ _), LinearMap.add_apply, map_add, h₁, h₂,
    ← realize_kappa, project_realize, hψ, one_smul] at he
  rw [← he]
  exact add_add_add_comm _ _ _ _

/-- Two terms are optimal in the nonproportional case, even against
plain rational linear maps for a putative single term. -/
theorem sharp (B : P.Aligned T) (ht : T.NegativeComplement)
    (hn : ¬ ∃ a : ℚ, a ≠ 0 ∧ ∀ x, r x = a * q x)
    {e d : V} (he : q e ≠ 0) (hd : r d ≠ 0) :
    TwoTerms P T e d ∧
      ∀ (L : even r →ₗ[ℚ] even q) (F : even q →ₗ[ℚ] even r), ¬ OneTerm e d L F :=
  ⟨D.two_terms hp h B ht e hd, fun _ _ hh =>
    hn (hh.proportional he hd (D.iso hp h D.delta_sq))⟩

end Quadratic

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
