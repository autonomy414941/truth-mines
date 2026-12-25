/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Transcendence.Torsion.ZHat
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.Finite.Extension

/-!
# The absolute Galois group of a finite field

The Krull-topological group of a finite field is the profinite
completion of the integers, with arithmetic Frobenius as distinguished
generator.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite ProfiniteGrp
open TruthMines.Core.NumberTheory.Transcendence

namespace TruthMines.Core.NumberTheory.Arith

variable {K Ω : Type*} [Field K] [Fintype K] [Field Ω] [Algebra K Ω]

local notation "Frob" => FiniteField.frobeniusAlgEquivOfAlgebraic
local notation "Stage" => FiniteGaloisIntermediateField K Ω

private local instance positiveDegree (L : Stage) : NeZero (Module.finrank K L) :=
  ⟨Module.finrank_pos.ne'⟩

private local instance finiteStage (L : Stage) : Finite L :=
  Module.finite_of_finite K

private def finiteFrobeniusPower (L : Stage) (x : ZHat) : Gal(L/K) :=
  Frob K L ^ (ZHat.mod (Module.finrank K L) x).val

private theorem finiteFrobeniusPower_zero (L : Stage) :
    finiteFrobeniusPower L 0 = 1 := by
  simp [finiteFrobeniusPower]

private theorem finiteFrobeniusPower_add (L : Stage) (x y : ZHat) :
    finiteFrobeniusPower L (x+y) = finiteFrobeniusPower L x * finiteFrobeniusPower L y := by
  simp only [finiteFrobeniusPower,map_add,ZMod.val_add]
  let a := (ZHat.mod (Module.finrank K L) x).val + (ZHat.mod (Module.finrank K L) y).val
  calc
    _ = Frob K L ^ (a % orderOf (Frob K L)) :=
      congrArg (fun m => Frob K L ^ (a % m))
        (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L).symm
    _ = _ := by rw [pow_mod_orderOf]; exact pow_add _ _ _

private theorem finiteFrobeniusPower_natCast (L : Stage) (n : ℕ) :
    finiteFrobeniusPower L n = Frob K L ^ n := by
  rw [finiteFrobeniusPower,map_natCast,ZMod.val_natCast,
    ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L,pow_mod_orderOf]

private theorem finiteFrobeniusPower_continuous (L : Stage) :
    Continuous (finiteFrobeniusPower L) :=
  (continuous_of_discreteTopology (f :=
    fun n : ZMod (Module.finrank K L) => Frob K L ^ n.val)).comp (ZHat.continuous_mod _)

private theorem finiteFrobeniusPower_surjective (L : Stage) :
    Function.Surjective (finiteFrobeniusPower L) := by
  intro g
  obtain ⟨n,hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).2 g
  exact ⟨(n.val : ZHat), (finiteFrobeniusPower_natCast L n.val).trans hn⟩

variable [Algebra.IsAlgebraic K Ω]

private theorem finiteFrobenius_restriction (L : Stage) :
    (Frob K Ω).restrictNormalHom L = Frob K L := by
  ext x
  change ((Frob K Ω).restrictNormal L.toIntermediateField x : Ω) = _
  rw [AlgEquiv.restrictNormal_apply]
  simp only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rfl

private theorem finiteFrobeniusPower_continuous_profinite (L : Stageᵒᵖ) :
    @Continuous ZHat ((InfiniteGalois.asProfiniteGaloisGroupFunctor K Ω).obj L)
      inferInstance ((InfiniteGalois.asProfiniteGaloisGroupFunctor K Ω).obj L).toProfinite.toTop.str
      (finiteFrobeniusPower L.unop) := by
  letI : TopologicalSpace Gal(L.unop/K) :=
    ((InfiniteGalois.asProfiniteGaloisGroupFunctor K Ω).obj L).toProfinite.toTop.str
  exact (continuous_of_discreteTopology (f := fun n : ZMod (Module.finrank K L.unop) =>
    (Frob K L.unop ^ n.val))).comp (ZHat.continuous_mod _)

private theorem finiteFrobeniusPower_compat {L₁ L₂ : Stageᵒᵖ} (π : L₁ ⟶ L₂) (x : ZHat) :
    ((InfiniteGalois.asProfiniteGaloisGroupFunctor K Ω).map π)
      (finiteFrobeniusPower L₁.unop x) = finiteFrobeniusPower L₂.unop x := by
  let g : ZHat → (InfiniteGalois.asProfiniteGaloisGroupFunctor K Ω).obj L₂ := fun x =>
    ((InfiniteGalois.asProfiniteGaloisGroupFunctor K Ω).map π) (finiteFrobeniusPower L₁.unop x)
  let h : ZHat → (InfiniteGalois.asProfiniteGaloisGroupFunctor K Ω).obj L₂ :=
    finiteFrobeniusPower L₂.unop
  have hg : Continuous g := ((InfiniteGalois.asProfiniteGaloisGroupFunctor K Ω).map π).hom.continuous_toFun.comp
      (finiteFrobeniusPower_continuous_profinite L₁)
  have hh : Continuous h := finiteFrobeniusPower_continuous_profinite L₂
  refine congrFun (ZHat.denseRange_natCast.equalizer hg hh ?_) x
  funext n
  change ((InfiniteGalois.asProfiniteGaloisGroupFunctor K Ω).map π)
    (finiteFrobeniusPower L₁.unop n) = finiteFrobeniusPower L₂.unop n
  let s := InfiniteGalois.algEquivToLimit K Ω (Frob K Ω ^ n)
  have hs (L : Stage) : s.val (op L) = finiteFrobeniusPower L n := by
    rw [finiteFrobeniusPower_natCast]
    change (Frob K Ω ^ n).restrictNormalHom L = _
    rw [map_pow,finiteFrobenius_restriction]
  rw [← hs L₁.unop, ← hs L₂.unop]
  exact s.property π

/-- Exponentiation of arithmetic Frobenius by a profinite integer,
constructed in the actual finite Galois inverse limit. -/
private def frobeniusToLimit :
    Multiplicative ZHat →* ProfiniteGrp.limit (InfiniteGalois.asProfiniteGaloisGroupFunctor K Ω) where
  toFun x := ⟨fun L => finiteFrobeniusPower L.unop x.toAdd,
    fun _ _ π => finiteFrobeniusPower_compat π x.toAdd⟩
  map_one' := by
    apply ProfiniteGrp.limit_ext
    intro L
    exact finiteFrobeniusPower_zero L.unop
  map_mul' x y := by
    apply ProfiniteGrp.limit_ext
    intro L
    exact finiteFrobeniusPower_add L.unop x.toAdd y.toAdd

private theorem frobeniusToLimit_continuous :
    Continuous (frobeniusToLimit (K := K) (Ω := Ω)) := by
  apply continuous_induced_rng.mpr (continuous_pi _)
  intro L
  have hc : Continuous (Multiplicative.toAdd : Multiplicative ZHat → ZHat) := continuous_id
  exact (finiteFrobeniusPower_continuous_profinite L).comp hc

private theorem frobeniusToLimit_surjective :
    Function.Surjective (frobeniusToLimit (K := K) (Ω := Ω)) := by
  intro y
  let s (L : Stage) : Set ZHat := {x | finiteFrobeniusPower L x = y.val (op L)}
  have hc (L : Stage) : IsClosed (s L) :=
    isClosed_eq (finiteFrobeniusPower_continuous L) continuous_const
  have hn (L : Stage) : (s L).Nonempty :=
    finiteFrobeniusPower_surjective L _
  have hsub {L M : Stage} (h : L ≤ M) : s M ⊆ s L := by
    let π := (homOfLE h).op
    intro x hx
    change finiteFrobeniusPower M x = y.val (op M) at hx
    change finiteFrobeniusPower L x = y.val (op L)
    rw [← finiteFrobeniusPower_compat π, hx]
    exact y.property π
  have hdir : Directed (· ⊇ ·) s := by
    intro L M
    exact ⟨L ⊔ M, hsub le_sup_left, hsub le_sup_right⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    s hdir hn (fun L => (hc L).isCompact) hc
  refine ⟨Multiplicative.ofAdd x, ?_⟩
  apply ProfiniteGrp.limit_ext
  intro L
  exact (Set.mem_iInter.mp hx) L.unop

variable [IsAlgClosed Ω]

local instance finiteFieldExtensionIsGalois : IsGalois K Ω := by
  letI : IsAlgClosure K Ω := ⟨inferInstance,inferInstance⟩
  exact { to_isSeparable := inferInstance, to_normal := inferInstance }

private theorem finiteStage_exists_degree (n : ℕ) [NeZero n] :
    ∃ L : Stage, Module.finrank K L = n := by
  letI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  let E := FiniteField.Extension K (ringChar K) n
  let f : E →ₐ[K] Ω := IsAlgClosed.lift
  letI : FiniteDimensional K f.fieldRange := Module.Finite.equiv f.equivFieldRange.toLinearEquiv
  letI : IsGalois K f.fieldRange := IsGalois.of_algEquiv f.equivFieldRange
  refine ⟨⟨f.fieldRange⟩, ?_⟩
  change Module.finrank K f.fieldRange = n
  rw [← f.equivFieldRange.toLinearEquiv.finrank_eq]
  exact FiniteField.finrank_extension K (ringChar K) n

private theorem finiteFrobeniusPower_injective_mod (L : Stage) {x y : ZHat}
    (h : finiteFrobeniusPower L x = finiteFrobeniusPower L y) :
    ZHat.mod (Module.finrank K L) x = ZHat.mod (Module.finrank K L) y := by
  apply ZMod.val_injective
  let a : Fin (Module.finrank K L) := ⟨(ZHat.mod _ x).val, ZMod.val_lt _⟩
  let b : Fin (Module.finrank K L) := ⟨(ZHat.mod _ y).val, ZMod.val_lt _⟩
  have hab : a = b := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).1
    (show Frob K L ^ a.val = Frob K L ^ b.val from h)
  exact congrArg Fin.val hab

private theorem frobeniusToLimit_injective :
    Function.Injective (frobeniusToLimit (K := K) (Ω := Ω)) := by
  intro x y h
  apply Multiplicative.toAdd.injective
  apply ZHat.eq_of_mod
  intro n hn
  obtain ⟨L,hL⟩ := finiteStage_exists_degree (K := K) (Ω := Ω) n
  have he : finiteFrobeniusPower L x.toAdd = finiteFrobeniusPower L y.toAdd :=
    congrArg (fun s => s.val (op L)) h
  revert hn
  rw [← hL]
  intro hn
  exact finiteFrobeniusPower_injective_mod L he

/-- Frobenius exponentiation is the canonical topological group
isomorphism from the existing profinite integers to the actual
absolute Galois group of the finite field. -/
@[no_expose] def finiteFieldAbsoluteGaloisEquiv : Multiplicative ZHat ≃ₜ* Gal(Ω/K) :=
  ({
    (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (frobeniusToLimit (K := K) (Ω := Ω))
        ⟨frobeniusToLimit_injective, frobeniusToLimit_surjective⟩)
      frobeniusToLimit_continuous) with
    map_mul' := (frobeniusToLimit (K := K) (Ω := Ω)).map_mul' } :
    Multiplicative ZHat ≃ₜ* ProfiniteGrp.limit (InfiniteGalois.asProfiniteGaloisGroupFunctor K Ω)).trans
      (InfiniteGalois.continuousMulEquivToLimit K Ω).symm

theorem finiteFieldAbsoluteGaloisEquiv_natCast (n : ℕ) :
    finiteFieldAbsoluteGaloisEquiv (K := K) (Ω := Ω) (Multiplicative.ofAdd (n : ZHat)) =
      Frob K Ω ^ n := by
  apply (InfiniteGalois.continuousMulEquivToLimit K Ω).injective
  change (InfiniteGalois.continuousMulEquivToLimit K Ω)
    ((InfiniteGalois.continuousMulEquivToLimit K Ω).symm _) = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply ProfiniteGrp.limit_ext
  intro L
  change finiteFrobeniusPower L.unop n = (Frob K Ω ^ n).restrictNormalHom L.unop
  rw [finiteFrobeniusPower_natCast,map_pow,finiteFrobenius_restriction]

end TruthMines.Core.NumberTheory.Arith
