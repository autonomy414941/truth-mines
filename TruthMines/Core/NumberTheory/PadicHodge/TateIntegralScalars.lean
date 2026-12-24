module

public import TruthMines.Core.NumberTheory.PadicHodge.IntegralKummer
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Module.ZMod

/-!
# Integral scalars on the Tate module

The compatible roots defining the Tate module carry the canonical scalar
action of the actual ring of ℓ-adic integers. At level n the action is
through Mathlib's reduction ℤ_[ℓ] → ZMod (ℓ^n). The reduction maps are
locally constant, so the resulting action on the inverse limit is jointly
continuous for its product-subspace topology.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open scoped Padic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section General

variable (ℓ : ℕ) [Fact ℓ.Prime]
variable (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module ℤ (M n)]
variable [h : Fact (∀ n (x : M n), (ℓ^n : ℕ) • x = 0)]
variable (q : ∀ n, M (n+1) →ₗ[ℤ] M n)

/-- The natural scalar action at a finite ℓ-power torsion level. -/
abbrev adicFiniteModule (n : ℕ) : Module (ZMod (ℓ^n)) (M n) :=
  AddCommGroup.zmodModule (h.out n)

local instance (n : ℕ) : Module (ZMod (ℓ^n)) (M n) := adicFiniteModule ℓ M n

/-- The finite-stage action of the actual ℓ-adic integers via reduction. -/
abbrev adicStageModule (n : ℕ) : Module ℤ_[ℓ] (M n) :=
  Module.compHom (M n) (PadicInt.toZModPow n)

local instance (n : ℕ) : Module ℤ_[ℓ] (M n) := adicStageModule ℓ M n

omit [∀ n, Module ℤ (M n)] in
theorem adicStage_smul_eq (n : ℕ) (a : ℤ_[ℓ]) (x : M n) :
    a • x = (PadicInt.toZModPow n a) • x := rfl

omit [∀ n, Module ℤ (M n)] in
/-- A finite stage is scaled by the natural representative of the residue. -/
theorem adicStage_smul_nsmul (n : ℕ) (a : ℤ_[ℓ]) (x : M n) :
    a • x = (PadicInt.toZModPow n a).val • x := by
  let : NeZero (ℓ^n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  let r := PadicInt.toZModPow n a
  exact (congrArg (fun t : ZMod (ℓ^n) => t • x) (ZMod.natCast_zmod_val r).symm).trans
    (Nat.cast_smul_eq_nsmul (ZMod (ℓ^n)) r.val x)

theorem adicStage_transition (n : ℕ) (a : ℤ_[ℓ]) (x : M (n+1)) :
    q n (a • x) = a • q n x := by
  let : NeZero (ℓ^(n+1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  let r := PadicInt.toZModPow (n+1) a
  have hr : (r.val : ZMod (ℓ^n)) = PadicInt.toZModPow n a := by
    rw [ZMod.natCast_val]
    exact PadicInt.cast_toZModPow n (n+1) (Nat.le_succ n) a
  rw [adicStage_smul_nsmul ℓ M (n+1), adicStage_smul_eq ℓ M n, ← hr]
  change q n (r.val • x) = (r.val : ZMod (ℓ^n)) • q n x
  rw [Nat.cast_smul_eq_nsmul]
  exact map_nsmul (q n) r.val x

/-- The canonical module on compatible sequences of ℓ-power torsion groups. -/
abbrev adicLimitModule : Module ℤ_[ℓ] (compatibleSequences M q) where
  smul a x := ⟨fun n => a • x.val n, fun n =>
    (adicStage_transition ℓ M q n a (x.val (n+1))).trans (congrArg (a • ·) (x.prop n))⟩
  one_smul x := Subtype.ext (funext fun n => one_smul _ (x.val n))
  mul_smul a b x := Subtype.ext (funext fun n => mul_smul a b (x.val n))
  smul_zero a := Subtype.ext (funext fun n => (smul_zero a : a • (0 : M n) = 0))
  smul_add a x y := Subtype.ext (funext fun n => smul_add a (x.val n) (y.val n))
  add_smul a b x := Subtype.ext (funext fun n => add_smul a b (x.val n))
  zero_smul x := Subtype.ext (funext fun n => zero_smul _ (x.val n))

local instance : Module ℤ_[ℓ] (compatibleSequences M q) := adicLimitModule ℓ M q

@[simp] theorem adicLimit_smul_apply (a : ℤ_[ℓ]) (x : compatibleSequences M q) (n : ℕ) :
    (a • x).val n = a • x.val n := rfl

/-- Reduction of ℓ-adic integers is locally constant for the actual adic topology. -/
theorem toZModPow_locallyConstant (n : ℕ) :
    IsLocallyConstant (PadicInt.toZModPow n : ℤ_[ℓ] → ZMod (ℓ^n)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hp : 0 < (ℓ : ℝ) ^ (-n : ℤ) := zpow_pos (by exact_mod_cast (Fact.out : ℓ.Prime).pos) _
  filter_upwards [Metric.ball_mem_nhds x hp] with y hy
  apply sub_eq_zero.mp
  rw [← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)

variable [∀ n, TopologicalSpace (M n)] [∀ n, DiscreteTopology (M n)]

omit [∀ n, Module ℤ (M n)] in
theorem adicStage_joint_continuous (n : ℕ) :
    Continuous (fun z : ℤ_[ℓ] × M n => z.1 • z.2) := by
  apply continuous_prod_of_discrete_right.2
  intro x
  exact ((toZModPow_locallyConstant ℓ n).comp fun a : ZMod (ℓ^n) => a • x).continuous

/-- The canonical ℓ-adic scalar action is continuous for the inverse-limit
topology on the compatible sequences. -/
theorem adicLimit_joint_continuous :
    Continuous (fun z : ℤ_[ℓ] × compatibleSequences M q => z.1 • z.2) := by
  refine Continuous.subtype_mk (f := fun z : ℤ_[ℓ] × compatibleSequences M q =>
    fun n => z.1 • z.2.val n) ?_ _
  exact continuous_pi fun n =>
    (adicStage_joint_continuous ℓ M n).comp
      (continuous_fst.prodMk ((continuous_apply n).comp (continuous_subtype_val.comp continuous_snd)))

end General

section Tate

variable (K L : Type) [Field K] [Field L] [Algebra K L] (ℓ : ℕ) [Fact ℓ.Prime]

omit [Fact ℓ.Prime] in
theorem tateStage_annihilated (n : ℕ) (x : tateStages K L ℓ n) :
    (ℓ^n : ℕ) • x = 0 := by
  apply Subtype.ext
  change (show rootsOfUnity (ℓ^n) L from x).val^(ℓ^n) = 1
  exact (show rootsOfUnity (ℓ^n) L from x).prop

/-- The actual ℤ_[ℓ]-module structure on the Tate representation. -/
instance integralTateModule_adicModule : Module ℤ_[ℓ] (integralTateModule K L ℓ) := by
  let M := fun n => (discreteTopRep (tateStages K L ℓ n) : Type)
  letI : Fact (∀ n (x : M n), (ℓ^n : ℕ) • x = 0) := ⟨tateStage_annihilated K L ℓ⟩
  exact adicLimitModule ℓ M (fun n => (tateTransition K L ℓ n).hom.toLinearMap)

/-- The topology of the Tate module is compatible with ℓ-adic scalars. -/
instance integralTateModule_continuousAdic : ContinuousSMul ℤ_[ℓ] (integralTateModule K L ℓ) := by
  let M := fun n => (discreteTopRep (tateStages K L ℓ n) : Type)
  let : Fact (∀ n (x : M n), (ℓ^n : ℕ) • x = 0) := ⟨tateStage_annihilated K L ℓ⟩
  exact ⟨adicLimit_joint_continuous ℓ M (fun n => (tateTransition K L ℓ n).hom.toLinearMap)⟩

/-- The genuine Galois action on the integral Tate module is ℓ-adic linear. -/
theorem integralTate_adic_smul (g : Gal(L/K)) (a : ℤ_[ℓ]) (x : integralTateModule K L ℓ) :
    (integralTateModule K L ℓ).ρ g (a • x) = a • (integralTateModule K L ℓ).ρ g x := by
  apply Subtype.ext
  funext n
  let M := fun j => (discreteTopRep (tateStages K L ℓ j) : Type)
  let : Fact (∀ n (x : M n), (ℓ^n : ℕ) • x = 0) := ⟨tateStage_annihilated K L ℓ⟩
  let : Module (ZMod (ℓ^n)) (discreteTopRep (tateStages K L ℓ n)) := adicFiniteModule ℓ M n
  let : Module (ZMod (ℓ^n)) (tateStages K L ℓ n) := adicFiniteModule ℓ M n
  change (tateStages K L ℓ n).ρ g ((PadicInt.toZModPow n a) • x.val n) =
    (PadicInt.toZModPow n a) • (tateStages K L ℓ n).ρ g (x.val n)
  exact ZMod.map_smul ((tateStages K L ℓ n).ρ g).toAddMonoidHom _ _

/-- The actual Tate module as a topological Galois representation over the
actual ring of ℓ-adic integers. Its underlying group and topology are
those used by the integral Kummer isomorphism. -/
def integralTateAdicRep : TopRep ℤ_[ℓ] (Gal(L/K)) :=
  TopRep.of (X := integralTateModule K L ℓ) ⟨{
    toFun := fun g => ⟨{
      toFun := (integralTateModule K L ℓ).ρ g
      map_add' := map_add _
      map_smul' := fun a x => integralTate_adic_smul K L ℓ g a x
    }, ((integralTateModule K L ℓ).ρ g).continuous⟩
    map_one' := by
      apply ContinuousLinearMap.ext
      intro x
      change (integralTateModule K L ℓ).ρ 1 x = x
      rw [map_one]
      rfl
    map_mul' := fun g h => by
      apply ContinuousLinearMap.ext
      intro x
      change (integralTateModule K L ℓ).ρ (g*h) x =
        (integralTateModule K L ℓ).ρ g ((integralTateModule K L ℓ).ρ h x)
      rw [map_mul]
      rfl }⟩

variable [IsGalois K L]

theorem integralTateAdicRep_action_continuous :
    Continuous (fun z : Gal(L/K) × integralTateAdicRep K L ℓ =>
      (integralTateAdicRep K L ℓ).ρ z.1 z.2) :=
  limitTopRep_action_continuous (tateStages K L ℓ) (tateTransition K L ℓ)
    (tateStage_orbit_locallyConstant K L ℓ)

end Tate

end TruthMines.Core.NumberTheory.PadicHodge
