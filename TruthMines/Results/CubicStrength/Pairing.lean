module

public import TruthMines.Results.CubicStrength.Equations

@[expose] public section

/-! Any nonzero input to the trilinear form gives a perfect pairing.
Polarization then limits the size of a subspace of zeros of the cubic. -/

open Module MvPolynomial TruthMines.Core.Algebra.TensorStrength

namespace TruthMines.Results.CubicStrength

noncomputable section

variable {ι : Type} [Fintype ι] {K E : Type} [Field K] [Field E] [Algebra K E]

theorem polar {p : ℕ} [CharP K p] (hp : 3 < p) (L : IntermediateField K E)
    (D : E →ₗ[K] K) (b : Basis ι K L) (U : Submodule K (ι → K))
    (hu : ∀ x ∈ U, eval x (cubic (table D (fun i => (b i : E)))) = 0)
    (x y z : ι → K) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    D ((b.equivFun.symm x : E) * (b.equivFun.symm y : E) * (b.equivFun.symm z : E)) = 0 := by
  let f := L.val.toLinearMap.comp b.equivFun.symm.toLinearMap
  have hh (v : ι → K) (hv : v ∈ U) : D ((f v)^3) = 0 := by
    have := hu v hv
    rw [eval_cubic, basis_table] at this
    rw [pow_succ, pow_two]
    exact this
  have he : (6 : K) • (f x * f y * f z) =
      (f (x+y+z))^3 - (f (x+y))^3 - (f (x+z))^3 - (f (y+z))^3 +
        (f x)^3 + (f y)^3 + (f z)^3 := by
    simp only [map_add,Algebra.smul_def,map_ofNat]
    ring
  have hh' := congrArg D he
  simp only [map_smul, smul_eq_mul, map_add D, map_sub D,
    hh _ (U.add_mem (U.add_mem hx hy) hz), hh _ (U.add_mem hx hy), hh _ (U.add_mem hx hz),
    hh _ (U.add_mem hy hz), hh _ hx, hh _ hy, hh _ hz, sub_zero, add_zero] at hh'
  exact (mul_eq_zero.mp hh').resolve_left (six_ne_zero hp)

theorem half {p : ℕ} [CharP K p] (hp : 3 < p) (L : IntermediateField K E)
    (D : E →ₗ[K] K) (hd : D 1 = 1) (b : Basis ι K L) :
    Fintype.card ι ≤ 2 * strength (cubic (table D (fun i => (b i : E)))) := by
  obtain ⟨U,hc,hu⟩ := equations hp (homogeneous (table D (fun i => (b i : E))))
  by_cases h : U = ⊥
  · rw [h] at hc
    simp [codim] at hc
    omega
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let f := L.val.toLinearMap.comp b.equivFun.symm.toLinearMap
  let B := ((LinearMap.mul K E).compl₁₂
    ((LinearMap.mulLeft K (f x)).comp (f.comp U.subtype)) f).compr₂ D
  have hinj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    by_contra hy0
    let a : L := b.equivFun.symm x * b.equivFun.symm y.val
    have ha : a ≠ 0 :=
      mul_ne_zero (map_ne_zero_iff b.equivFun.symm b.equivFun.symm.injective |>.mpr hx0)
        ((map_ne_zero_iff b.equivFun.symm b.equivFun.symm.injective).mpr
          (fun he => hy0 (Subtype.ext he)))
    have he := LinearMap.congr_fun hy (b.equivFun a⁻¹)
    change D ((a : E) * (b.equivFun.symm (b.equivFun a⁻¹) : E)) = 0 at he
    rw [LinearEquiv.symm_apply_apply, ← IntermediateField.coe_mul, mul_inv_cancel₀ ha,
      IntermediateField.coe_one, hd] at he
    exact one_ne_zero he
  have hb : B.range ≤ U.dualAnnihilator := by
    rintro _ ⟨y,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun z hz =>
      polar hp L D b U hu x y.val z hx y.property hz
  have hr := Submodule.finrank_mono hb
  rw [LinearMap.finrank_range_of_inj hinj] at hr
  have hm : finrank K U ≤ finrank K U.dualAnnihilator := hr
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [finrank_pi] at he
  unfold codim at hc
  omega

end
end TruthMines.Results.CubicStrength
