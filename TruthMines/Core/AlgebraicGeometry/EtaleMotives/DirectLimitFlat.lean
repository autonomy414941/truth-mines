module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Flatness under directed limits

The algebraic input for affine ind-étale root covers is closure of
flatness under directed module limits. Use the native tensor-product
direct-limit equivalence and the native criterion for a component to
become zero.

Reference: Stacks Project, Lemma 10.39.3.
-/

@[expose] public section
open TensorProduct

universe u v
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

/-- A directed limit of flat modules is flat. -/
theorem flat_moduleDirectLimit {R : Type u} {ι : Type v} [CommRing R]
    [Preorder ι] [DecidableEq ι] [Nonempty ι] [IsDirectedOrder ι]
    {G : ι → Type u} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (f · · ·)]
    [∀ i, Module.Flat R (G i)] : Module.Flat R (Module.DirectLimit G f) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ k hk
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot]
  let e := TensorProduct.directLimitRight f N
  let e' := TensorProduct.directLimitRight f N'
  obtain ⟨i, a, ha⟩ := Module.DirectLimit.exists_of (e x)
  have hx' : x = e.symm
      (Module.DirectLimit.of R ι (N ⊗[R] G ·)
        (fun i j h => LinearMap.lTensor N (f i j h)) i a) := by
    rw [ha, e.symm_apply_apply]
  have hcomm (i : ι) (a : N ⊗[R] G i) :
      e' (k.rTensor (Module.DirectLimit G f) (e.symm
        (Module.DirectLimit.of R ι (N ⊗[R] G ·)
          (fun i j h => LinearMap.lTensor N (f i j h)) i a))) =
      Module.DirectLimit.of R ι (N' ⊗[R] G ·)
        (fun i j h => LinearMap.lTensor N' (f i j h)) i (k.rTensor (G i) a) := by
    induction a using TensorProduct.inductionOn with
    | tmul n g => simp [e, e']
    | add a b ha hb => simp only [map_add, ha, hb]
  have hzero : Module.DirectLimit.of R ι (N' ⊗[R] G ·)
      (fun i j h => LinearMap.lTensor N' (f i j h)) i (k.rTensor (G i) a) = 0 := by
    rw [← hcomm, ← hx', hx, map_zero]
  obtain ⟨j, hij, hj⟩ := Module.DirectLimit.of.zero_exact hzero
  have hc (a : N ⊗[R] G i) :
      k.rTensor (G j) (LinearMap.lTensor N (f i j hij) a) =
        LinearMap.lTensor N' (f i j hij) (k.rTensor (G i) a) := by
    induction a using TensorProduct.inductionOn with
    | tmul n g => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  have hz : LinearMap.lTensor N (f i j hij) a = 0 := by
    apply (Module.Flat.rTensor_preserves_injective_linearMap (M := G j) k hk)
    rw [hc, hj, map_zero]
  apply e.injective
  rw [← ha, map_zero, ← Module.DirectLimit.of_f (hij := hij), hz, map_zero]

/-- The native algebra direct limit is flat over the base if every
component is flat over it. -/
theorem flat_algebraDirectLimit {R : Type u} {ι : Type v} [CommRing R]
    [Preorder ι] [DecidableEq ι] [Nonempty ι] [IsDirectedOrder ι]
    {G : ι → Type u} [∀ i, CommRing (G i)] [∀ i, Algebra R (G i)]
    (f : ∀ i j, i ≤ j → G i →ₐ[R] G j) [DirectedSystem G (f · · ·)]
    [∀ i, Module.Flat R (G i)] : Module.Flat R (_root_.DirectLimit G f) := by
  let f' := fun i j h => (f i j h).toLinearMap
  let _ : DirectedSystem G (f' · · ·) := by
    constructor
    · intro i x
      exact DirectedSystem.map_self' f x
    · intro i j k hij hjk x
      exact DirectedSystem.map_map' f hij hjk x
  let _ : Module.Flat R (Module.DirectLimit G f') := flat_moduleDirectLimit f'
  let e₁ : Module.DirectLimit G f' →ₗ[R] _root_.DirectLimit G f :=
    Module.DirectLimit.lift R ι G f' (_root_.DirectLimit.Module.of R ι G f)
      (fun i j h x => _root_.DirectLimit.Module.of_f)
  let e₂ : _root_.DirectLimit G f →ₗ[R] Module.DirectLimit G f' :=
    _root_.DirectLimit.Module.lift R ι G f (Module.DirectLimit.of R ι G f')
      (fun i j h x => Module.DirectLimit.of_f)
  have he₁ (i : ι) (x : G i) : e₁ (Module.DirectLimit.of R ι G f' i x) =
      _root_.DirectLimit.Module.of R ι G f i x :=
    Module.DirectLimit.lift_of _ _ x
  have he₂ (i : ι) (x : G i) : e₂ (_root_.DirectLimit.Module.of R ι G f i x) =
      Module.DirectLimit.of R ι G f' i x := rfl
  let e : Module.DirectLimit G f' ≃ₗ[R] _root_.DirectLimit G f :=
    LinearEquiv.ofLinearMap e₁ e₂
      (by
        apply _root_.DirectLimit.Module.hom_ext
        intro i
        apply LinearMap.ext
        intro x
        change e₁ (e₂ (_root_.DirectLimit.Module.of R ι G f i x)) =
          _root_.DirectLimit.Module.of R ι G f i x
        rw [he₂, he₁])
      (by
        apply Module.DirectLimit.hom_ext
        intro i
        apply LinearMap.ext
        intro x
        change e₂ (e₁ (Module.DirectLimit.of R ι G f' i x)) =
          Module.DirectLimit.of R ι G f' i x
        rw [he₁, he₂])
  exact Module.Flat.of_linearEquiv e.symm

/-- A flatness criterion for a base ring covered by finite coefficient
lifts. In particular this applies to a ring that is a directed colimit:
any finite relation in a module is already expressed over one stage. -/
theorem flat_of_finite_coefficient_lifts {ι : Type v} {A : ι → Type u} {R M : Type u}
    [CommRing R] [AddCommGroup M] [Module R M]
    [∀ i, CommRing (A i)] [∀ i, Algebra (A i) R]
    [∀ i, Module (A i) M] [∀ i, IsScalarTower (A i) R M]
    [∀ i, Module.Flat (A i) M]
    (hcover : ∀ {n : ℕ} (f : Fin n → R), ∃ (i : ι) (f' : Fin n → A i),
      ∀ j, algebraMap (A i) R (f' j) = f j) : Module.Flat R M := by
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f x h
  obtain ⟨i, f', hf'⟩ := hcover f
  have h' : ∑ j, f' j • x j = 0 := by
    calc
      _ = ∑ j, (algebraMap (A i) R (f' j)) • x j := by
        apply Finset.sum_congr rfl
        intro j _
        exact (IsScalarTower.algebraMap_smul R (f' j) (x j)).symm
      _ = 0 := by simpa only [hf'] using h
  obtain ⟨k, a, y, hx, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h'
  refine ⟨k, (fun j t => algebraMap (A i) R (a j t)), y, ?_, ?_⟩
  · intro j
    simpa only [IsScalarTower.algebraMap_smul] using hx j
  · intro t
    calc
      _ = ∑ j, algebraMap (A i) R (f' j * a j t) := by simp_rw [map_mul, hf']
      _ = 0 := by rw [← map_sum, ha, map_zero]

section SequentialAlgebras

variable {R : Type u} [CommRing R]
variable {G : ℕ → Type u} [∀ i, CommRing (G i)] [∀ i, Algebra R (G i)]
variable (f : ∀ i j, i ≤ j → G i →ₐ[R] G j)
variable [DirectedSystem G (f · · ·)]

local notation "D" => _root_.DirectLimit G f
local notation "I" => _root_.DirectLimit.Algebra.of G f

/-- Every finite tuple in a sequential algebra colimit lifts to a
common stage above any given index. -/
theorem algebraDirectLimit_finite_lift_ge (i : ℕ) {n : ℕ} (x : Fin n → D) :
    ∃ j, i ≤ j ∧ ∃ y : Fin n → G j, ∀ t, I j (y t) = x t := by
  have he (t : Fin n) : ∃ (j : ℕ) (y : G j), I j y = x t := by
    induction x t using _root_.DirectLimit.induction f with
    | _ j y => exact ⟨j,y,rfl⟩
  choose j y hy using he
  let k := max i (Finset.univ.sup j)
  have hk (t : Fin n) : j t ≤ k :=
    le_trans (Finset.le_sup (f := j) (Finset.mem_univ t)) (le_max_right _ _)
  refine ⟨k, le_max_left _ _, fun t => f (j t) k (hk t) (y t), ?_⟩
  intro t
  rw [_root_.DirectLimit.Algebra.of_f, hy]

/-- The canonical map from any stage of a sequential system of flat
algebra maps into its actual direct limit is flat. The relation is
lifted to a common later stage and then solved there. -/
theorem flat_of_algebraDirectLimit
    (hf : ∀ i j h, (f i j h).toRingHom.Flat) (i : ℕ) :
    (I i).toRingHom.Flat := by
  let _ : Algebra (G i) D := (I i).toRingHom.toAlgebra
  change Module.Flat (G i) D
  apply Module.Flat.of_forall_isTrivialRelation
  intro n r x hx
  obtain ⟨j, hij, y, hy⟩ := algebraDirectLimit_finite_lift_ge f i x
  change ∑ t, I i (r t) * x t = 0 at hx
  let z : G j := ∑ t, f i j hij (r t) * y t
  have hz : I j z = 0 := by
    simp only [z, map_sum, map_mul, _root_.DirectLimit.Algebra.of_f, hy]
    exact hx
  have hz' : I j z = I j 0 := hz.trans (map_zero _).symm
  change (⟦⟨j,z⟩⟧ : D) = ⟦⟨j,0⟩⟧ at hz'
  obtain ⟨k, hk⟩ := Quotient.exact hz'
  have hjk : j ≤ k := hk.1
  have hzero : f j k hjk z = 0 := hk.2.2.trans (map_zero _)
  have hik : i ≤ k := le_trans hij hjk
  let _ : Algebra (G i) (G k) := (f i k hik).toRingHom.toAlgebra
  let _ : Module.Flat (G i) (G k) := hf i k hik
  let y' : Fin n → G k := fun t => f j k hjk (y t)
  have hrel : ∑ t, r t • y' t = 0 := by
    change ∑ t, f i k hik (r t) * f j k hjk (y t) = 0
    simpa only [z, map_sum, map_mul, DirectedSystem.map_map' f] using hzero
  obtain ⟨s, a, v, hv, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  refine ⟨s, a, fun t => I k (v t), ?_, ha⟩
  intro t
  change x t = ∑ q, I i (a t q) * I k (v q)
  rw [← hy t, ← _root_.DirectLimit.Algebra.of_f (hij := hjk)]
  change I k (y' t) = _
  rw [hv t, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  change I k (f i k hik (a t q) * v q) = _
  rw [map_mul, _root_.DirectLimit.Algebra.of_f]

end SequentialAlgebras

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
