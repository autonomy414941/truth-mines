module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisTorsionCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.FiniteLevelLifting
public import TruthMines.Core.NumberTheory.PadicHodge.PadicResidueLimit
public import TruthMines.Core.NumberTheory.Transcendence.Torsion.ZHat

/-!
# Compatible p-adic elliptic torsion coordinates

Use the prescribed prime-power basis at each finite level, with its native
geometric point action. A compatible family of the actual finite matrices
determines an integral p-adic matrix, with the specified reductions and the
identity and multiplication laws. The shifted level convention agrees with
the existing p-adic residue-limit theorem through its native ring maps.
-/

@[expose] public section

noncomputable section

open WeierstrassCurve
open TruthMines.Core.NumberTheory.Transcendence

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-- Canonical reduction ring homomorphism `ℤ_[ℓ] →+* ZMod (ellLvl ℓ n)` compatible with
`PadicInt.toZModPow (n + 1)` and `ZHat.mod (ellLvl ℓ n)`. -/
def toZModEllLvl (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) : ℤ_[ℓ] →+* ZMod (ellLvl ℓ n) :=
  (ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ n)) (ZMod (ellLvl ℓ n))).comp
    (PadicInt.toZModPow (n + 1))

theorem toZModEllLvl_comp_proj (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [NeZero ℓ] (n : ℕ) :
    (toZModEllLvl ℓ n).comp (ZHat.proj ⟨ℓ, hℓ.out⟩) = ZHat.mod (ellLvl ℓ n) :=
  ZHat.eq_mod (ellLvl ℓ n) _

theorem padicInt_ext_of_toZModEllLvl {ℓ : ℕ} [Fact ℓ.Prime] {x y : ℤ_[ℓ]}
    (h : ∀ n : ℕ, toZModEllLvl ℓ n x = toZModEllLvl ℓ n y) :
    x = y := by
  refine PadicInt.ext_of_toZModPow.mp fun k ↦ ?_
  cases k with
  | zero =>
    have : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ n =>
    let ψ : ZMod (ellLvl ℓ n) →+* ZMod (ℓ ^ (n + 1)) :=
      ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ n).symm) (ZMod (ℓ ^ (n + 1)))
    have hn := congrArg ψ (h n)
    simpa [toZModEllLvl, ψ] using hn

/-- The genuine shifted reductions commute with the successive finite
residue transition, directly from the native p-adic reduction maps. -/
theorem zmod_castHom_toZModEllLvl (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (n : ℕ) (x : ℤ_[ℓ]) :
    ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n)) (toZModEllLvl ℓ (n + 1) x) =
      toZModEllLvl ℓ n x := by
  have h := DFunLike.congr_fun
    (PadicInt.zmod_cast_comp_toZModPow (p := ℓ) (n + 1) (n + 2) (Nat.le_succ (n + 1))) x
  change ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1)))
    (PadicInt.toZModPow (n + 2) x) = PadicInt.toZModPow (n + 1) x at h
  have hc :
      (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))).comp
        (ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ (n + 1))) (ZMod (ellLvl ℓ (n + 1)))) =
      (ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ n)) (ZMod (ellLvl ℓ n))).comp
        (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1)))) := by
    rw [ZMod.castHom_comp, ZMod.castHom_comp]
  unfold toZModEllLvl
  simp only [RingHom.comp_apply]
  rw [← h]
  exact DFunLike.congr_fun hc (PadicInt.toZModPow (n + 2) x)

/-- The kernel of the shifted residue map is the actual prime-power ideal. -/
theorem toZModEllLvl_eq_zero_iff_dvd (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (z : ℤ_[ℓ]) :
    toZModEllLvl ℓ n z = 0 ↔ (ℓ : ℤ_[ℓ]) ^ (n + 1) ∣ z := by
  have heqv : toZModEllLvl ℓ n z = 0 ↔ PadicInt.toZModPow (n + 1) z = 0 := by
    constructor
    · intro h0
      let ψ : ZMod (ellLvl ℓ n) →+* ZMod (ℓ ^ (n + 1)) :=
        ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ n).symm) (ZMod (ℓ ^ (n + 1)))
      have hc := congrArg ψ h0
      simpa [toZModEllLvl, ψ] using hc
    · intro h0
      unfold toZModEllLvl
      simp [h0]
  rw [heqv, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

/-- A p-adic integer with nonzero first shifted residue is a unit.
The shared kernel criterion and the native p-adic norm criterion suffice. -/
theorem padicInt_isUnit_of_toZModEllLvl_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    {x : ℤ_[ℓ]} (hx : toZModEllLvl ℓ 0 x ≠ 0) : IsUnit x := by
  apply PadicInt.isUnit_iff.mpr
  refine le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
  intro h
  apply hx
  apply (toZModEllLvl_eq_zero_iff_dvd ℓ 0 x).mpr
  simpa only [Nat.zero_add, pow_one] using (PadicInt.norm_lt_one_iff_dvd x).mp h

/-- A compatible sequence in the shifted prime-power normal form has an
integral p-adic lift. Transport the sequence to the ordinary powers and apply
the existing native residue-limit theorem. -/
theorem exists_padicInt_of_ellLvl_seq {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [NeZero ℓ]
    (x : ∀ n : ℕ, ZMod (ellLvl ℓ n))
    (hx : ∀ n : ℕ, ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n)) (x (n + 1)) = x n) :
    ∃ z : ℤ_[ℓ], ∀ n : ℕ, toZModEllLvl ℓ n z = x n := by
  let a : ∀ n : ℕ, ZMod (ℓ ^ n) := fun n => match n with
    | 0 => 0
    | n + 1 => ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ n).symm) _ (x n)
  have ha_step : ∀ n : ℕ,
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (a (n + 1)) = a n := by
    intro n
    cases n with
    | zero =>
      have : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    | succ n =>
      simp only [a]
      rw [← hx n]
      simp only [← RingHom.comp_apply, ZMod.castHom_comp]
  have ha : ∀ m n : ℕ, ∀ h : m ≤ n,
      ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ ^ m)) (a n) = a m := by
    intro m n h
    induction h with
    | refl => simp
    | @step n h ih =>
      rw [← ZMod.castHom_comp (pow_dvd_pow ℓ h) (pow_dvd_pow ℓ (Nat.le_succ n)),
        RingHom.comp_apply, ha_step, ih]
  obtain ⟨z, hz⟩ := TruthMines.Core.NumberTheory.PadicHodge.exists_of_compatible_residues ℓ a ha
  refine ⟨z, fun n => ?_⟩
  change ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ n)) _ (PadicInt.toZModPow (n + 1) z) = x n
  rw [hz]
  change ((ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ n)) (ZMod (ellLvl ℓ n))).comp
    (ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ n).symm) (ZMod (ℓ ^ (n + 1))))) (x n) = x n
  rw [ZMod.castHom_comp, ZMod.castHom_apply, ZMod.cast_id]


/-- Projective-limit `ℓ`-adic torsion matrix `padicTorsionMat Ψ_an hcompat σ : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]`
built from a `ℓ^{n+1}`-torsion basis tower `Ψ_an` whose induced finite
Galois matrices satisfy the consecutive reduction identities. -/
def padicTorsionMat
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup (Affine.baseChange W.toAffine qbar) (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val)
    (σ : GQ) : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] :=
  fun i j ↦
    (exists_padicInt_of_ellLvl_seq
      (fun n ↦
        haveI : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
        (galoisTorsionRep (Ψ_an n) σ).val i j)
      (fun n ↦ congrFun (congrFun (hcompat σ n) i) j)).choose

@[simp]
theorem toZModEllLvl_padicTorsionMat
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup (Affine.baseChange W.toAffine qbar) (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val)
    (σ : GQ) (n : ℕ) (i j : Fin 2) :
    have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    toZModEllLvl ℓ n (padicTorsionMat Ψ_an hcompat σ i j) =
      (galoisTorsionRep (Ψ_an n) σ).val i j := by
  dsimp [padicTorsionMat]
  exact (exists_padicInt_of_ellLvl_seq
    (fun m ↦
      have : NeZero (ellLvl ℓ m) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) m⟩
      (galoisTorsionRep (Ψ_an m) σ).val i j)
    (fun m ↦ congrFun (congrFun (hcompat σ m) i) j)).choose_spec n

theorem padicTorsionMat_map_toZModEllLvl
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup (Affine.baseChange W.toAffine qbar) (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val)
    (σ : GQ) (n : ℕ) :
    have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    (padicTorsionMat Ψ_an hcompat σ).map (toZModEllLvl ℓ n) =
      (galoisTorsionRep (Ψ_an n) σ).val := by
  ext i j
  exact toZModEllLvl_padicTorsionMat Ψ_an hcompat σ n i j

@[simp]
theorem padicTorsionMat_one
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup (Affine.baseChange W.toAffine qbar) (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val) :
    padicTorsionMat Ψ_an hcompat 1 = 1 := by
  refine Matrix.ext fun i j ↦ padicInt_ext_of_toZModEllLvl (ℓ := ℓ) fun n ↦ ?_
  have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
  rw [toZModEllLvl_padicTorsionMat, map_one, Units.val_one]
  fin_cases i <;> fin_cases j <;> simp

theorem padicTorsionMat_mul
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup (Affine.baseChange W.toAffine qbar) (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val)
    (σ τ_g : GQ) :
    padicTorsionMat Ψ_an hcompat (σ * τ_g) =
      padicTorsionMat Ψ_an hcompat σ * padicTorsionMat Ψ_an hcompat τ_g := by
  refine Matrix.ext fun i j ↦ padicInt_ext_of_toZModEllLvl (ℓ := ℓ) fun n ↦ ?_
  have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
  rw [toZModEllLvl_padicTorsionMat, map_mul, Units.val_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul,
    toZModEllLvl_padicTorsionMat]

end TruthMines.Core.NumberTheory.EllipticArithmetic
