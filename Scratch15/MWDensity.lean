module

public import Scratch15.GramDensity
public import Scratch15.ShaOrbit

/-! The Gaussian sum on all rational points with its native relative height. -/
@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Topology Set Real
open TruthMines.Core.NumberTheory.EllipticArithmetic
open scoped Classical

namespace Projection.Thermal
variable {F : Type} [Field F] [NumberField F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
  {r : ℕ} {P : Fin r → W.toAffine.Point}

def weight (s : ℝ) (x : W.toAffine.Point) :=
  exp (-π * numberFieldNeronTatePairing W x x / s^2)

def theta (s : ℝ) := ∑' x, weight W s x

def evaluate (P : Fin r → W.toAffine.Point)
    (u : (Fin r → ℤ) × AddCommGroup.torsion W.toAffine.Point) : W.toAffine.Point :=
  u.2.val + ∑ i, u.1 i • P i

omit [NumberField F] [W.IsElliptic] in
theorem eval_mod (u : (Fin r → ℤ) × AddCommGroup.torsion W.toAffine.Point) :
    modTorsion W (evaluate W P u) = ∑ i, u.1 i • (modTorsion W ∘ P) i := by
  have h0 : modTorsion W u.2.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr u.2.prop
  simp only [evaluate,map_add,h0,zero_add,map_sum,map_zsmul,Function.comp_apply]

omit [NumberField F] [W.IsElliptic] in
theorem eval_bijective (hi : LinearIndependent ℤ P) (hl : pointLattice W P = ⊤) :
    Function.Bijective (evaluate W P) := by
  constructor
  · intro u v he
    have hm := congrArg (modTorsion W) he
    rw [eval_mod,eval_mod] at hm
    have hu := Fintype.linearIndependent_iffₛ.mp ((linearIndependent_modTorsion_iff W P).mpr hi)
    have hz : u.1 = v.1 := funext (hu _ _ hm)
    rw [evaluate,evaluate,hz] at he
    exact Prod.ext hz (Subtype.ext (add_right_cancel he))
  · intro x
    have hx : modTorsion W x ∈ pointLattice W P := by rw [hl]; trivial
    rw [pointLattice_eq_span, Submodule.mem_toAddSubgroup,
      Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨z,hz⟩ := hx
    let y := ∑ i, z i • P i
    have hy : modTorsion W y = modTorsion W x := by
      simp only [y,map_sum,map_zsmul]
      exact hz
    have ht : x-y ∈ AddCommGroup.torsion W.toAffine.Point := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change modTorsion W (x-y) = 0
      rw [map_sub,hy,sub_self]
    exact ⟨(z,⟨x-y,ht⟩),sub_add_cancel x y⟩

theorem weight_eval (s : ℝ) (u : (Fin r → ℤ) × AddCommGroup.torsion W.toAffine.Point) :
    weight W s (evaluate W P u) = lattice (numberFieldBsdHeightMatrix W P) s u.1 := by
  have ht := (AddCommGroup.mem_torsion u.2.val).mp u.2.prop
  rw [weight,evaluate,lattice,bil,numberFieldBsdHeightMatrix_quad_zsmul,
    numberFieldNeronTatePairing_add_left,numberFieldNeronTatePairing_eq_zero_of_torsion W ht,
    zero_add,numberFieldNeronTatePairing_comm W _ (u.2.val + _),
    numberFieldNeronTatePairing_add_left,numberFieldNeronTatePairing_eq_zero_of_torsion W ht,
    zero_add,numberFieldNeronTatePairing_self]

theorem theta_lattice (hi : LinearIndependent ℤ P) (hl : pointLattice W P = ⊤)
    {s : ℝ} (hs : 1 ≤ s) :
    theta W s = Nat.card (AddCommGroup.torsion W.toAffine.Point) *
      ∑' z, lattice (numberFieldBsdHeightMatrix W P) s z := by
  let A := AddCommGroup.torsion W.toAffine.Point
  let : Finite A := WeierstrassCurve.Affine.finite_torsion
  let : Fintype A := Fintype.ofFinite A
  let f := lattice (numberFieldBsdHeightMatrix W P) s
  let e := Equiv.ofBijective _ (eval_bijective W hi hl)
  have hs' : Summable f := by
    obtain ⟨M,h,hm,_⟩ := square (numberFieldBsdHeightMatrix_posDef W hi)
    exact (lattice_hasSum hm h hs).summable
  have H : Summable (fun u : (Fin r → ℤ) × A => f u.1) :=
    (summable_prod_of_nonneg (fun _ => (exp_pos _).le)).mpr
      ⟨fun _ => Summable.of_finite, by simp only [tsum_const,nsmul_eq_mul];exact hs'.mul_left _⟩
  have he : theta W s = ∑' u : (Fin r → ℤ) × A, f u.1 := by
    rw [theta, ← e.tsum_eq]
    exact tsum_congr fun u => weight_eval W s u
  rw [he,H.tsum_prod]
  simp only [tsum_const,nsmul_eq_mul,tsum_mul_left]
  rfl

theorem theta_limit :
    Tendsto (fun s : ℝ => theta W s / s^Module.finrank ℤ W.toAffine.Point)
      atTop (𝓝 ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) /
        √(mordellWeilRegulator W))) := by
  obtain ⟨P,hi,hl⟩ := exists_basis_modTorsion W
  have h := (lattice_limit (numberFieldBsdHeightMatrix_posDef W hi)).const_mul
    (Nat.card (AddCommGroup.torsion W.toAffine.Point):ℝ)
  rw [← numberFieldBsdRegulator_eq_mordellWeilRegulator W P hi hl,numberFieldBsdRegulator,
    div_eq_mul_inv]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  rw [theta_lattice W hi hl hs,Fintype.card_fin,mul_div_assoc]

end Projection.Thermal
