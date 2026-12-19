import TruthMines.FewDistances.LargeRatio.SixGeometry
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Sequences
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Convex.Hull

open scoped BigOperators
open Finset Filter Topology Matrix

namespace TruthMines.FewDistances.LargeRatio
namespace SWSix
universe uClasses
open SWSixGeometry
/-- Complete six-class fixed-limit count, with no assumed partition or
normal form. -/
theorem six_class_fixed_limit_le_twenty_five
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (I : Fin 6 → Type uClasses) [∀ i,Fintype (I i)] [∀ i,Nonempty (I i)]
    (X : ∀ i : Fin 6,I i → E) (R : Fin 6 → E)
    (size : ∀ i,Fintype.card (I i)≤6)
    (unit : ∀ i (p q : I i),p≠q → ‖X i p-X i q‖=1)
    (long : ∀ i j,i≠j → ‖R i-R j‖=1)
    (W : ∀ i j,i≠j → LongCrossWitness (X i) (X j) (R i-R j) {z | ‖z‖≤1}) :
    ∑ i,Fintype.card (I i)≤25 := by
  classical
  obtain ⟨S,SC,h,b,H⟩ := six_equilateral_parallel_partition dim R long
  have NC : (Sᶜ).card=3 := by rw [Finset.card_compl,SC,Fintype.card_fin]
  let a : Fin 3 ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S |>.trans SC)).symm
  let c : Fin 3 ≃ ↥(Sᶜ) := (Fintype.equivFinOfCardEq (Fintype.card_coe (Sᶜ) |>.trans NC)).symm
  let iA (i : Fin 3) := (a i).val
  let iB (i : Fin 3) := (c i).val
  let A (i : Fin 3) := R (iA i)
  let B (i : Fin 3) := R (iB i)
  have ai : Function.Injective iA := fun i j Z => a.injective (Subtype.ext Z)
  have bi : Function.Injective iB := fun i j Z => c.injective (Subtype.ext Z)
  have mix (i j) : iA i≠iB j := by
    intro eq
    have hb := Finset.mem_compl.mp (c j).property
    apply hb
    change iB j ∈ S
    rw [← eq]
    exact (a i).property
  have ha (i) : h (A i)+b=1 := by
    have H' := H (iA i)
    rw [if_pos (a i).property] at H'
    exact H'
  have hb (i) : h (B i)+b=0 := by
    have H' := H (iB i)
    rw [if_neg (Finset.mem_compl.mp (c i).property)] at H'
    exact H'
  let p := A 0
  let q := B 0
  have hp : h (p-q)=1 := by
    rw [map_sub]
    dsimp [p,q]
    linarith [ha 0,hb 0]
  have onto : Function.Surjective h := fun t => ⟨t • (p-q),by rw [map_smul,hp,smul_eq_mul,mul_one]⟩
  have rh : Module.finrank ℝ h.range=1 := by rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_self]
  have rk : Module.finrank ℝ h.ker=2 := by
    have J := h.finrank_range_add_finrank_ker
    omega
  let D := (Module.finBasis ℝ h.ker).reindex (finCongr rk)
  let L : Plane →ₗ[ℝ] E :=
    { toFun := fun z => z.1 • (D 0).val+z.2 • (D 1).val
      map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add]; module
      map_smul' := by
        intro c x
        change (c*x.1) • (D 0).val+(c*x.2) • (D 1).val =
          c • (x.1 • (D 0).val+x.2 • (D 1).val)
        rw [smul_add,smul_smul,smul_smul] }
  have hL (z) : h (L z)=0 := by
    have D0 := LinearMap.mem_ker.mp (D 0).property
    have D1 := LinearMap.mem_ker.mp (D 1).property
    change h (z.1 • (D 0).val+z.2 • (D 1).val)=0
    rw [map_add,map_smul,map_smul,D0,D1,smul_zero,smul_zero,add_zero]
  have onPlane (v : E) (hv : h v=0) : ∃ z : Plane,L z=v := by
    let u : h.ker := ⟨v,hv⟩
    refine ⟨(D.repr u 0,D.repr u 1),?_⟩
    have E := congrArg Subtype.val (D.sum_repr u)
    rw [Fin.sum_univ_two] at E
    exact E
  have span : Submodule.span ℝ (insert (p-q) (LinearMap.range L : Set E))=⊤ := by
    apply top_unique
    intro v _
    let K := Submodule.span ℝ (insert (p-q) (LinearMap.range L : Set E))
    have extra : h (v-h v • (p-q))=0 := by rw [map_sub,map_smul,hp,smul_eq_mul,mul_one,sub_self]
    obtain ⟨u,U⟩ := onPlane _ extra
    have E : v=h v • (p-q)+L u := by rw [U]; abel
    rw [E]
    apply K.add_mem
    · exact K.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (LinearMap.mem_range_self L _))
  have ca (i) : ∃ x : Plane,L x=A i-p :=
    onPlane _ (by rw [map_sub]; dsimp [p]; linarith [ha i,ha 0])
  have cb (i) : ∃ x : Plane,L x=B i-q :=
    onPlane _ (by rw [map_sub]; dsimp [q]; linarith [hb i,hb 0])
  choose P pEq using ca
  choose Q qEq using cb
  have longA (i j) (ne : i≠j) : ‖L (P i-P j)‖=1 := by
    rw [map_sub,pEq,pEq,sub_sub_sub_cancel_right]
    exact long _ _ (ai.ne ne)
  have longB (i j) (ne : i≠j) : ‖L (Q i-Q j)‖=1 := by
    rw [map_sub,qEq,qEq,sub_sub_sub_cancel_right]
    exact long _ _ (bi.ne ne)
  have mixed (i j) : (p+L (P i))-(q+L (Q j))=A i-B j := by rw [pEq,qEq]; abel
  let IA (i) := I (iA i)
  let IB (i) := I (iB i)
  have count := six_fixed_parallel_layers_complete dim IA IB L p q P Q span h hp hL (by omega)
    (fun i => X (iA i)) (fun j => X (iB j)) (fun i => unit (iA i)) (fun j => unit (iB j))
    (fun i => size (iA i)) (fun j => size (iB j)) longA longB
    (fun i j => by rw [mixed]; exact long _ _ (mix i j))
    (fun i j => by rw [mixed]; exact W _ _ (mix i j))
    (fun i j ne => by rw [map_sub,pEq,pEq,sub_sub_sub_cancel_right]; exact W _ _ (ai.ne ne))
    (fun i j ne => by rw [map_sub,qEq,qEq,sub_sub_sub_cancel_right]; exact W _ _ (bi.ne ne))
  have Ea : (∑ i,Fintype.card (IA i))=∑ j∈S,Fintype.card (I j) :=
    (Equiv.sum_comp a (fun j : S => Fintype.card (I j.val))).trans (Finset.sum_coe_sort S (fun j : Fin 6 => Fintype.card (I j)))
  have Eb : (∑ i,Fintype.card (IB i))=∑ j∈Sᶜ,Fintype.card (I j) :=
    (Equiv.sum_comp c (fun j : ↥(Sᶜ) => Fintype.card (I j.val))).trans (Finset.sum_coe_sort Sᶜ (fun j : Fin 6 => Fintype.card (I j)))
  rw [Ea,Eb,Finset.sum_add_sum_compl] at count
  exact count

noncomputable def witnessedSeminorm
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) : Seminorm ℝ E :=
  normSeminorm ℝ E ⊔ F.sup (fun j => (normSeminorm ℝ ℝ).comp (f j))

theorem norm_le_witnessedSeminorm
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) (x : E) :
    ‖x‖ ≤ witnessedSeminorm F f x := by
  rw [witnessedSeminorm, Seminorm.sup_apply]
  exact le_max_left _ _

theorem witness_le_witnessedSeminorm
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) (x : E)
    {i : J} (hi : i∈F) : |f i x| ≤ witnessedSeminorm F f x := by
  have h := Seminorm.le_finset_sup_apply
    (p := fun j => (normSeminorm ℝ ℝ).comp (f j)) (x := x) hi
  rw [witnessedSeminorm, Seminorm.sup_apply]
  change ‖f i x‖ ≤ _ at h
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_right _ _)

theorem witnessedSeminorm_eq_one
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) (x : E)
    (hx : ‖x‖≤1) (hf : ∀ j ∈ F, |f j x|≤1)
    {i : J} (hi : i∈F) (hw : f i x=1) :
    witnessedSeminorm F f x=1 := by
  apply le_antisymm
  · rw [witnessedSeminorm, Seminorm.sup_apply]
    apply max_le hx
    apply Seminorm.finset_sup_apply_le zero_le_one
    intro j hj
    change ‖f j x‖ ≤ 1
    simpa only [Real.norm_eq_abs] using hf j hj
  · have h := witness_le_witnessedSeminorm F f x hi
    rwa [hw,abs_one] at h

theorem witnessedSeminorm_eq_zero_implies
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) (x : E)
    (hx : witnessedSeminorm F f x=0) : x=0 := by
  have h := norm_le_witnessedSeminorm F f x
  rw [hx] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))


theorem core_of_separating_seminorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (hzero : ∀ x, p x=0 → x=0) :
    @NormedSpace.Core ℝ E _ _ _ ⟨p⟩ := by
  let _ : Norm E := ⟨p⟩
  exact { norm_nonneg := apply_nonneg p
          norm_smul := map_smul_eq_mul p
          norm_triangle := map_add_le_add p
          norm_eq_zero_iff := fun x => ⟨hzero x, fun hx => by subst x; exact map_zero p⟩ }

theorem witnessed_norm_core
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) :
    @NormedSpace.Core ℝ E _ _ _ ⟨witnessedSeminorm F f⟩ :=
  core_of_separating_seminorm (witnessedSeminorm F f)
    (witnessedSeminorm_eq_zero_implies F f)


@[instance_reducible] noncomputable def witnessedGroup
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) : NormedAddCommGroup E :=
  @NormedAddCommGroup.ofCore ℝ E _ _ _ ⟨witnessedSeminorm F f⟩
    (witnessed_norm_core F f)

@[instance_reducible] noncomputable def witnessedSpace
    {E J : Type*} [g₀ : NormedAddCommGroup E] [s₀ : NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) :
    letI : NormedAddCommGroup E := witnessedGroup F f
    NormedSpace ℝ E := by
  let g := witnessedGroup F f
  let h := @witnessed_norm_core E J g₀ s₀ F f
  letI : NormedAddCommGroup E := g
  letI : Module ℝ E := s₀.toModule
  exact NormedSpace.ofCore h

theorem witnessedGroup_realizes
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) (x : E)
    (hx : ‖x‖≤1) (hf : ∀ j ∈ F, |f j x|≤1)
    {i : J} (hi : i∈F) (hw : f i x=1) :
    letI : NormedAddCommGroup E := witnessedGroup F f
    ‖x‖=1 :=
  witnessedSeminorm_eq_one F f x hx hf hi hw


theorem realized_norming_functional
    {E J : Type*} [g₀ : NormedAddCommGroup E] [s₀ : NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) (x : E)
    (hx : ‖x‖≤1) (hf : ∀ j ∈ F, |f j x|≤1)
    {i : J} (hi : i∈F) (hw : f i x=1) :
    letI : NormedAddCommGroup E := witnessedGroup F f
    letI : NormedSpace ℝ E := @witnessedSpace E J g₀ s₀ F f
    ∃ g : E →L[ℝ] ℝ, (∀ z, g z=f i z) ∧ ‖g‖=1 ∧ ‖x‖=1 := by
  have hdom (z : E) := witness_le_witnessedSeminorm F f z hi
  have hunit := witnessedGroup_realizes F f x hx hf hi hw
  let ns := @witnessedSpace E J g₀ s₀ F f
  let _ : NormedAddCommGroup E := @witnessedGroup E J g₀ s₀ F f
  let _ : NormedSpace ℝ E := ns
  have hb (z : E) : ‖f i z‖ ≤ 1 * ‖z‖ := by
    rw [Real.norm_eq_abs,one_mul]
    exact hdom z
  let g : E →L[ℝ] ℝ := (f i).mkContinuous 1 hb
  have hle : ‖g‖ ≤ 1 := (f i).mkContinuous_norm_le zero_le_one hb
  have hlower := g.le_opNorm x
  change ‖f i x‖≤‖g‖*‖x‖ at hlower
  rw [hw,norm_one,hunit,mul_one] at hlower
  exact ⟨g,fun _ => rfl,le_antisymm hle hlower,hunit⟩


/-- Build a norm realizing an arbitrary finite list of prescribed unit vectors,
without assuming they fit inside the reference unit ball. -/
theorem finite_witnesses_realize_unit_vectors
    {E J : Type*} [g₀ : NormedAddCommGroup E] [s₀ : NormedSpace ℝ E]
    [Fintype J] (x : J → E) (f : J → E →ₗ[ℝ] ℝ)
    (bound : ∀ i j, |f i (x j)|≤1) (sat : ∀ j, f j (x j)=1) :
    let M : ℝ := 1+∑ j, ‖x j‖
    let F : J → E →ₗ[ℝ] ℝ := fun i => M • f i
    let z : J → E := fun j => M⁻¹ • x j
    letI : NormedAddCommGroup E := @witnessedGroup E J g₀ s₀ Finset.univ F
    ∀ j, ‖z j‖=1 := by
  classical
  let M : ℝ := 1+∑ j, ‖x j‖
  have Mp : 0<M := by
    dsimp [M]
    have H : 0≤∑ j, ‖x j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
    linarith
  have bM (j : J) : ‖x j‖≤M := by
    have H := Finset.single_le_sum (fun i _ => norm_nonneg (x i)) (Finset.mem_univ j)
    dsimp [M]; linarith
  let F : J → E →ₗ[ℝ] ℝ := fun i => M • f i
  let T : E →ₗ[ℝ] E := M⁻¹ • LinearMap.id
  have eq (i j : J) : F i (T (x j)) = f i (x j) := by
    change M*f i (M⁻¹ • x j)=f i (x j)
    rw [map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
  have nb (j : J) : ‖T (x j)‖≤1 := by
    change ‖M⁻¹ • x j‖≤1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Mp),←div_eq_inv_mul]
    exact (div_le_one Mp).mpr (bM j)
  change ∀ j, @norm E (@witnessedGroup E J g₀ s₀ Finset.univ F).toNorm (T (x j))=1
  intro j
  exact @witnessedGroup_realizes E J g₀ s₀ Finset.univ F (T (x j)) (nb j)
    (fun i _ => by rw [eq]; exact bound i j) j (Finset.mem_univ j) (by rw [eq,sat])

abbrev SixLongIndex := {p : Fin 6 × Fin 6 // p.1≠p.2}
abbrev SixShortIndex (I : Fin 6 → Type*) :=
    Σ i : Fin 6, {p : I i × I i // p.1≠p.2}
abbrev SixCrossIndex (I : Fin 6 → Type*) :=
    Σ p : SixLongIndex, I p.val.1 × I p.val.2
abbrev SixUnitIndex (I : Fin 6 → Type*) := SixLongIndex ⊕ SixShortIndex I

def sixUnitVectors
    {E : Type*} [AddCommGroup E] (I : Fin 6 → Type*) (R : Fin 6 → E)
    (X : ∀ i,I i → E) : SixUnitIndex I → E
  | .inl p => R p.val.1-R p.val.2
  | .inr ⟨i,p⟩ => X i p.val.1-X i p.val.2

/-- Realize all long and short unit differences and all cross witnesses in
one actual limiting norm, preserving the size of the six classes. -/
theorem six_class_count_from_finite_witnesses
    {E : Type*} [g0 : NormedAddCommGroup E] [s0 : NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=3)
    (I : Fin 6 → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (R : Fin 6 → E) (X : ∀ i,I i → E)
    (size : ∀ i, Fintype.card (I i)≤6)
    (f : SixUnitIndex I → E →ₗ[ℝ] ℝ)
    (fb : ∀ i j, |f i (sixUnitVectors I R X j)|≤1)
    (fs : ∀ j, f j (sixUnitVectors I R X j)=1)
    (g : SixCrossIndex I → E →ₗ[ℝ] ℝ)
    (gb : ∀ i j, |g i (sixUnitVectors I R X j)|≤1)
    (gs : ∀ i, g i (R i.1.val.1-R i.1.val.2)=1)
    (gm : ∀ i (p : I i.1.val.1) (q : I i.1.val.2),
      g i ((X i.1.val.1 p-X i.1.val.2 q)-
        (X i.1.val.1 i.2.1-X i.1.val.2 i.2.2))≤0) :
    ∑ i,Fintype.card (I i)≤25 := by
  classical
  let Z := sixUnitVectors I R X
  let M : ℝ := 1+∑ j, ‖Z j‖
  have Mp : 0<M := by
    dsimp [M]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (SixUnitIndex I)))
      (fun j _ => norm_nonneg (Z j))]
  let K := SixUnitIndex I ⊕ SixCrossIndex I
  let H : K → E →ₗ[ℝ] ℝ := Sum.elim (fun i => M • f i) (fun j => M • g j)
  let y (j) := M⁻¹ • Z j
  have Hb (i : K) (j : SixUnitIndex I) : |H i (y j)|≤1 := by
    cases i with
    | inl k =>
      change |M*f k (M⁻¹ • Z j)|≤1
      rw [map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
      exact fb k j
    | inr k =>
      change |M*g k (M⁻¹ • Z j)|≤1
      rw [map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
      exact gb k j
  have Hs (j : SixUnitIndex I) : H (Sum.inl j) (y j)=1 := by
    change M*f j (M⁻¹ • Z j)=1
    rw [map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
    exact fs j
  have yb (j : SixUnitIndex I) : ‖y j‖≤1 := by
    have B : ‖Z j‖≤∑ l, ‖Z l‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (Z k)) (Finset.mem_univ j)
    rw [show y j=M⁻¹ • Z j by rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr Mp.le)]
    rw [←div_eq_inv_mul]
    exact (div_le_iff₀ Mp).mpr (by dsimp [M]; linarith)

  have Uold (j : SixUnitIndex I) : witnessedSeminorm Finset.univ H (y j)=1 :=
    witnessedSeminorm_eq_one Finset.univ H _ (yb j) (fun k _ => Hb k j)
      (Finset.mem_univ (Sum.inl j)) (Hs j)
  have Gold (i : SixCrossIndex I) (z : E) :
      |H (Sum.inr i) z|≤witnessedSeminorm Finset.univ H z :=
    witness_le_witnessedSeminorm Finset.univ H z (Finset.mem_univ (Sum.inr i))
  letI : NormedAddCommGroup E := @witnessedGroup E K g0 s0 Finset.univ H
  letI : NormedSpace ℝ E := @witnessedSpace E K g0 s0 Finset.univ H
  let R' (i) := M⁻¹ • R i
  let X' (i) (j : I i) := M⁻¹ • X i j
  have short (i) (p q : I i) (ne : p≠q) : ‖X' i p-X' i q‖=1 := by
    have E' : X' i p-X' i q=y (Sum.inr ⟨i,⟨(p,q),ne⟩⟩) := by
      change M⁻¹ • X i p-M⁻¹ • X i q=M⁻¹ • (X i p-X i q)
      rw [smul_sub]
    rw [E']
    exact Uold _
  have long (i j : Fin 6) (ne : i≠j) : ‖R' i-R' j‖=1 := by
    have E' : R' i-R' j=y (Sum.inl ⟨(i,j),ne⟩) := by
      change M⁻¹ • R i-M⁻¹ • R j=M⁻¹ • (R i-R j)
      rw [smul_sub]
    rw [E']
    exact Uold _
  have C (i j : Fin 6) (ne : i≠j) :
      LongCrossWitness (X' i) (X' j) (R' i-R' j) {z | ‖z‖≤1} := by
    intro p q
    let k : SixCrossIndex I := ⟨⟨(i,j),ne⟩,(p,q)⟩
    refine ⟨H (Sum.inr k),?_,?_,?_⟩
    · change M * g k (M⁻¹ • R i-M⁻¹ • R j)=1
      rw [←smul_sub,map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
      exact gs k
    · intro z hz
      exact (Gold k z).trans hz
    · intro p' q'
      change M*g k ((M⁻¹ • X i p'-M⁻¹ • X j q')-(M⁻¹ • X i p-M⁻¹ • X j q))≤0
      rw [←smul_sub,←smul_sub,←smul_sub,map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
      exact gm k p' q'
  exact six_class_fixed_limit_le_twenty_five dim I X' R' size short long C

def pairing {I : Type*} [Fintype I] (f x : I → ℝ) : ℝ :=
  ∑ i, f i * x i

theorem pairing_tendsto {I N : Type*} [Fintype I]
    {L : Filter N} {fs xs : N → I → ℝ} {f x : I → ℝ}
    (hf : ∀ i, Tendsto (fun n => fs n i) L (𝓝 (f i)))
    (hx : ∀ i, Tendsto (fun n => xs n i) L (𝓝 (x i))) :
    Tendsto (fun n => pairing (fs n) (xs n)) L (𝓝 (pairing f x)) := by
  unfold pairing
  exact tendsto_finsetSum Finset.univ (fun i _ => (hf i).mul (hx i))

theorem support_limit {I N : Type*} [Fintype I]
    {L : Filter N} [NeBot L] {fs ts us vs : N → I → ℝ} {r : N → ℝ}
    {f t u v : I → ℝ}
    (hf : ∀ i, Tendsto (fun n => fs n i) L (𝓝 (f i)))
    (ht : ∀ i, Tendsto (fun n => ts n i) L (𝓝 (t i)))
    (hu : ∀ i, Tendsto (fun n => us n i) L (𝓝 (u i)))
    (hv : ∀ i, Tendsto (fun n => vs n i) L (𝓝 (v i)))
    (hr : Tendsto r L (𝓝 0))
    (hn : ∀ᶠ n in L, pairing (fs n) (ts n)+r n*pairing (fs n) (us n)=1)
    (ho : ∀ᶠ n in L, pairing (fs n) (vs n) ≤ pairing (fs n) (us n)) :
    pairing f t=1 ∧ pairing f v≤pairing f u := by
  have hT := pairing_tendsto hf ht
  have hU := pairing_tendsto hf hu
  have hV := pairing_tendsto hf hv
  have ht' : Tendsto (fun n => pairing (fs n) (ts n)+r n*pairing (fs n) (us n))
      L (𝓝 (pairing f t)) := by
    simpa only [zero_mul,add_zero] using hT.add (hr.mul hU)
  have hconst : Tendsto (fun n => pairing (fs n) (ts n)+r n*pairing (fs n) (us n))
      L (𝓝 (1:ℝ)) := (tendsto_congr' hn).2 tendsto_const_nhds
  exact ⟨tendsto_nhds_unique ht' hconst, le_of_tendsto_of_tendsto hV hU ho⟩

theorem finite_coordinate_subsequence {I : Type*} [Finite I]
    (xs : ℕ → I → ℝ) (lo hi : I → ℝ)
    (hb : ∀ n i, xs n i ∈ Set.Icc (lo i) (hi i)) :
    ∃ x : I → ℝ, (∀ i, x i ∈ Set.Icc (lo i) (hi i)) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ i, Tendsto (fun n => xs (k n) i) atTop (𝓝 (x i)) := by
  let K : Set (I → ℝ) := Set.pi Set.univ (fun i => Set.Icc (lo i) (hi i))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hmem (n : ℕ) : xs n ∈ K := fun i _ => hb n i
  obtain ⟨x,hx,k,hk,hconv⟩ := hK.tendsto_subseq hmem
  exact ⟨x, (fun i => hx i (Set.mem_univ i)), k, hk, tendsto_pi_nhds.mp hconv⟩


theorem pairing_of_linear_single (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (x : Fin 3 → ℝ) :
    pairing (fun i => f (Pi.single i 1)) x = f x := by
  have decomp : (∑ i : Fin 3, x i • Pi.single i (1:ℝ)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  conv_rhs => rw [←decomp]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,smul_eq_mul,mul_comm]

theorem endpoint_support_coefficients
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin 3 → ℝ) →ₗ[ℝ] E) (haxis : ∀ i : Fin 3, ‖T (Pi.single i 1)‖ ≤ 1)
    (ts us vs : Fin 3 → ℝ) {r : ℝ} (hr : 0<r)
    (hn : ‖T (ts+r • us)‖ = 1) (hm : ‖T (ts+r • vs)‖ ≤ 1) :
    ∃ f : Fin 3 → ℝ, (∀ i, |f i|≤1) ∧
      pairing f ts + r*pairing f us = 1 ∧ pairing f vs≤pairing f us := by
  obtain ⟨g,hg,hng⟩ := exists_dual_vector'' ℝ (T (ts+r • us))
  let G := g.toLinearMap.comp T
  let f := fun i => G (Pi.single i 1)
  have hpair (x : Fin 3 → ℝ) : pairing f x = g (T x) := pairing_of_linear_single G x
  have hnorm (x : Fin 3 → ℝ) : |g (T x)| ≤ ‖T x‖ := by
    rw [←Real.norm_eq_abs]
    exact (g.le_opNorm (T x)).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hg (norm_nonneg (T x)))
  refine ⟨f,fun i => (hnorm _).trans (haxis i), ?_, ?_⟩
  · rw [hpair,hpair,←smul_eq_mul,←map_smul,←map_add,←map_smul,←map_add,hng,hn]
    norm_num
  · have h2 := (le_abs_self _).trans ((hnorm (ts+r • vs)).trans hm)
    rw [hn] at hng
    norm_num at hng
    simp only [map_add,map_smul,smul_eq_mul] at h2 hng
    rw [hpair,hpair]
    exact le_of_mul_le_mul_left (by linarith [hng,h2] : r * g (T vs) ≤ r * g (T us)) hr

theorem finite_unit_directions_extract_supports
    {J : Type*} [Fintype J]
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (T : ∀ n, (Fin 3 → ℝ) →ₗ[ℝ] E n)
    (axes : ∀ n (i : Fin 3), ‖T n (Pi.single i 1)‖≤1)
    (X : ℕ → J → Fin 3 → ℝ) (x : J → Fin 3 → ℝ)
    (hX : ∀ j i, Tendsto (fun n => X n j i) atTop (𝓝 (x j i)))
    (unit : ∀ n j, ‖T n (X n j)‖=1) :
    ∃ f : J → Fin 3 → ℝ, (∀ i j, |pairing (f i) (x j)|≤1) ∧
      ∀ j, pairing (f j) (x j)=1 := by
  classical
  have witnesses (n : ℕ) (j : J) :
      ∃ f : Fin 3→ℝ, (∀ i, |f i|≤1) ∧ (∀ k, |pairing f (X n k)|≤1) ∧ pairing f (X n j)=1 := by
    obtain ⟨g,hg,hgx⟩ := exists_dual_vector'' ℝ (T n (X n j))
    let L := g.toLinearMap.comp (T n)
    let f := fun i => L (Pi.single i 1)
    have eq (z : Fin 3→ℝ) : pairing f z=g (T n z) := pairing_of_linear_single L z
    have le (z : Fin 3→ℝ) : |g (T n z)|≤‖T n z‖ := by
      rw [←Real.norm_eq_abs]
      exact (g.le_opNorm (T n z)).trans (by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right hg (norm_nonneg (T n z))))
    refine ⟨f,(fun i => (le _).trans (axes n i)),(fun k => by rw [eq]; exact (le _).trans (unit n k).le),?_⟩
    rw [eq,hgx,unit]; norm_num
  choose F hF allF diagF using witnesses
  let Y (n : ℕ) (p : J × Fin 3) := F n p.1 p.2
  obtain ⟨z,hz,k,hk,cv⟩ := finite_coordinate_subsequence Y (fun _ => -1) (fun _ => 1)
    (fun n p => abs_le.mp (hF n p.1 p.2))
  let f (j : J) (i : Fin 3) := z (j,i)
  have hp (i j : J) : Tendsto (fun n => pairing (F (k n) i) (X (k n) j)) atTop
      (𝓝 (pairing (f i) (x j))) :=
    pairing_tendsto (fun q => cv (i,q)) (fun q => (hX j q).comp hk.tendsto_atTop)
  refine ⟨f,(fun i j => le_of_tendsto_of_tendsto (hp i j).abs tendsto_const_nhds
    (.of_forall (fun n => allF (k n) i j))),fun j => ?_⟩
  exact tendsto_nhds_unique (hp j j)
    ((tendsto_congr' (.of_forall (fun n => diagF (k n) j))).2 tendsto_const_nhds)

def rowFunctional (f : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := pairing f
    map_add' := by intro x y; simp [pairing,Finset.sum_add_distrib,mul_add]
    map_smul' := by
      intro a x
      change (∑ i, f i*(a*x i)) = a*(∑ i, f i*x i)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring) }

/-- Extract one supporting functional at a prescribed cross offset.  Its
inequalities on all normalized short and long directions are retained. -/
theorem finite_cross_offset_extract_witness
    {J K : Type*} [Fintype J] [Fintype K]
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (T : ∀ n, (Fin 3 → ℝ) →ₗ[ℝ] E n)
    (axes : ∀ n (i : Fin 3), ‖T n (Pi.single i 1)‖≤1)
    (X : ℕ → J → Fin 3 → ℝ) (x : J → Fin 3 → ℝ)
    (xConv : ∀ j i, Tendsto (fun n => X n j i) atTop (𝓝 (x j i)))
    (unit : ∀ n j, ‖T n (X n j)‖=1)
    (t u : ℕ → Fin 3 → ℝ) (t₀ u₀ : Fin 3 → ℝ)
    (tConv : ∀ i, Tendsto (fun n => t n i) atTop (𝓝 (t₀ i)))
    (uConv : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (u₀ i)))
    (V : ℕ → K → Fin 3 → ℝ) (v : K → Fin 3 → ℝ)
    (vConv : ∀ j i, Tendsto (fun n => V n j i) atTop (𝓝 (v j i)))
    (r : ℕ → ℝ) (rPos : ∀ n, 0<r n) (rConv : Tendsto r atTop (𝓝 0))
    (main : ∀ n, ‖T n (t n+r n • u n)‖=1)
    (other : ∀ n j, ‖T n (t n+r n • V n j)‖≤1) :
    ∃ f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, f t₀=1 ∧ (∀ j, |f (x j)|≤1) ∧
       (∀ j, f (v j-u₀)≤0) := by
  classical
  have existsF (n : ℕ) : ∃ f : Fin 3 → ℝ, (∀ i, |f i|≤1) ∧
      (∀ j, |pairing f (X n j)|≤1) ∧
      pairing f (t n)+r n*pairing f (u n)=1 ∧
      ∀ j, pairing f (V n j)≤pairing f (u n) := by
    obtain ⟨g,hg,hng⟩ := exists_dual_vector'' ℝ (T n (t n+r n • u n))
    let F := g.toLinearMap.comp (T n)
    let f := fun i => F (Pi.single i 1)
    have pair (z : Fin 3 → ℝ) : pairing f z=g (T n z) := pairing_of_linear_single F z
    have gnorm (z : Fin 3 → ℝ) : |g (T n z)|≤‖T n z‖ := by
      rw [←Real.norm_eq_abs]
      exact (g.le_opNorm _).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hg (norm_nonneg (T n z)))
    have linear (z : Fin 3 → ℝ) :
        pairing f (t n)+r n*pairing f z = g (T n (t n+r n • z)) := by
      rw [pair,pair,map_add,map_smul,map_add,map_smul,smul_eq_mul]
    have sat : pairing f (t n)+r n*pairing f (u n)=1 := by rw [linear,hng,main]; norm_num
    refine ⟨f,fun i => (gnorm _).trans (axes _ _),?_,sat,?_⟩
    · intro j
      rw [pair]
      exact (gnorm _).trans_eq (unit n j)
    · intro j
      have H := (le_abs_self _).trans ((gnorm _).trans (other n j))
      rw [←linear] at H
      exact le_of_mul_le_mul_left (by linarith) (rPos n)
  choose F fb fX fmain fother using existsF
  obtain ⟨a,_,k,hk,cF⟩ :=
    finite_coordinate_subsequence F (fun _ => -1) (fun _ => 1)
      (fun n i => abs_le.mp (fb n i))
  have ct := pairing_tendsto cF (fun i => (tConv i).comp hk.tendsto_atTop)
  have cu := pairing_tendsto cF (fun i => (uConv i).comp hk.tendsto_atTop)
  have cr := rConv.comp hk.tendsto_atTop
  have eq : pairing a t₀=1 := by
    have hL : Tendsto (fun n => pairing (F (k n)) (t (k n))+
        r (k n)*pairing (F (k n)) (u (k n))) atTop (𝓝 (pairing a t₀)) := by
      simpa using ct.add (cr.mul cu)
    have hR : Tendsto (fun n => pairing (F (k n)) (t (k n))+
        r (k n)*pairing (F (k n)) (u (k n))) atTop (𝓝 1) :=
      (tendsto_congr' (.of_forall (fun n => fmain (k n)))).2 tendsto_const_nhds
    exact tendsto_nhds_unique hL hR
  refine ⟨rowFunctional a,eq,?_,?_⟩
  · intro j
    exact le_of_tendsto_of_tendsto
      (pairing_tendsto cF (fun i => (xConv j i).comp hk.tendsto_atTop)).abs
      tendsto_const_nhds (.of_forall (fun n => fX (k n) j))
  · intro j
    rw [map_sub]
    exact sub_nonpos.mpr (le_of_tendsto_of_tendsto
      (pairing_tendsto cF (fun i => (vConv j i).comp hk.tendsto_atTop)) cu
      (.of_forall (fun n => fother (k n) j)))


/-- A convergent large-ratio sequence with six fixed labeled short classes
of size at most six already has at most 25 points. The norms may vary. -/
theorem six_class_varying_norm_convergent_le_twenty_five
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (T : ∀ n, (Fin 3 → ℝ) →ₗ[ℝ] E n)
    (axes : ∀ n (i : Fin 3), ‖T n (Pi.single i 1)‖≤1)
    (I : Fin 6 → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (R : ℕ → Fin 6 → Fin 3 → ℝ) (R₀ : Fin 6 → Fin 3 → ℝ)
    (X : ∀ (n : ℕ) (i : Fin 6), I i → Fin 3 → ℝ)
    (X₀ : ∀ i : Fin 6, I i → Fin 3 → ℝ)
    (size : ∀ i, Fintype.card (I i)≤6)
    (Rcv : ∀ i j, Tendsto (fun n => R n i j) atTop (𝓝 (R₀ i j)))
    (Xcv : ∀ i (p : I i) j, Tendsto (fun n => X n i p j) atTop (𝓝 (X₀ i p j)))
    (unit : ∀ n i (p q : I i), p≠q → ‖T n (X n i p-X n i q)‖=1)
    (long : ∀ n i j, i≠j → ‖T n (R n i-R n j)‖=1)
    (r : ℕ → ℝ) (rPos : ∀ n,0<r n) (rCv : Tendsto r atTop (𝓝 0))
    (cross : ∀ n i j, i≠j → ∀ p : I i, ∀ q : I j,
      ‖T n ((R n i-R n j)+r n • (X n i p-X n j q))‖=1) :
    ∑ i,Fintype.card (I i)≤25 := by
  classical
  let V (n : ℕ) := sixUnitVectors I (R n) (X n)
  let V₀ := sixUnitVectors I R₀ X₀
  have cv (j : SixUnitIndex I) (i : Fin 3) :
      Tendsto (fun n => V n j i) atTop (𝓝 (V₀ j i)) := by
    cases j with
    | inl p => exact (Rcv _ _).sub (Rcv _ _)
    | inr p => exact (Xcv _ _ _).sub (Xcv _ _ _)
  have uv (n : ℕ) (j : SixUnitIndex I) : ‖T n (V n j)‖=1 := by
    cases j with
    | inl p => exact long n _ _ p.property
    | inr p => exact unit n _ _ _ p.2.property
  obtain ⟨f,fb,fs⟩ := finite_unit_directions_extract_supports T axes V V₀ cv uv
  have gw (k : SixCrossIndex I) :
      ∃ g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, g (R₀ k.1.val.1-R₀ k.1.val.2)=1 ∧
      (∀ j, |g (V₀ j)|≤1) ∧
      ∀ p : I k.1.val.1, ∀ q : I k.1.val.2,
        g ((X₀ k.1.val.1 p-X₀ k.1.val.2 q)-
          (X₀ k.1.val.1 k.2.1-X₀ k.1.val.2 k.2.2))≤0 := by
    let i := k.1.val.1
    let j := k.1.val.2
    let t (n : ℕ) := R n i-R n j
    let u (n : ℕ) := X n i k.2.1-X n j k.2.2
    let Z (n : ℕ) (p : I i × I j) := X n i p.1-X n j p.2
    obtain ⟨g,gt,gV,gM⟩ := finite_cross_offset_extract_witness T axes V V₀ cv uv
      t u (R₀ i-R₀ j) (X₀ i k.2.1-X₀ j k.2.2)
      (fun q => (Rcv i q).sub (Rcv j q)) (fun q => (Xcv i _ q).sub (Xcv j _ q))
      Z (fun p => X₀ i p.1-X₀ j p.2)
      (fun p q => (Xcv i p.1 q).sub (Xcv j p.2 q)) r rPos rCv
      (fun n => cross n i j k.1.property _ _)
      (fun n p => (cross n i j k.1.property p.1 p.2).le)
    exact ⟨g,gt,gV,fun p q => gM (p,q)⟩
  choose g gs gb gm using gw
  have dim : Module.finrank ℝ (Fin 3 → ℝ)=3 := by simp
  exact six_class_count_from_finite_witnesses dim I R₀ X₀ size (fun j => rowFunctional (f j)) fb fs g gb gs gm


/-- No coordinate convergence assumption remains: a uniform chart bound
gives a simultaneous finite subsequence. -/
theorem six_class_varying_norm_bounded_le_twenty_five
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (T : ∀ n, (Fin 3 → ℝ) →ₗ[ℝ] E n)
    (axes : ∀ n (i : Fin 3), ‖T n (Pi.single i 1)‖≤1)
    (I : Fin 6 → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (R : ℕ → Fin 6 → Fin 3 → ℝ)
    (X : ∀ (n : ℕ) (i : Fin 6), I i → Fin 3 → ℝ)
    (size : ∀ i, Fintype.card (I i)≤6)
    (M : ℝ) (RB : ∀ n i j, |R n i j|≤M) (XB : ∀ n i (p : I i) j, |X n i p j|≤M)
    (unit : ∀ n i (p q : I i), p≠q → ‖T n (X n i p-X n i q)‖=1)
    (long : ∀ n i j, i≠j → ‖T n (R n i-R n j)‖=1)
    (r : ℕ → ℝ) (rPos : ∀ n,0<r n) (rCv : Tendsto r atTop (𝓝 0))
    (cross : ∀ n i j, i≠j → ∀ p : I i, ∀ q : I j,
      ‖T n ((R n i-R n j)+r n • (X n i p-X n j q))‖=1) :
    ∑ i,Fintype.card (I i)≤25 := by
  let J := (Fin 6 ⊕ (Σ i : Fin 6,I i)) × Fin 3
  let U (n : ℕ) (j : J) : ℝ :=
    match j.1 with
    | Sum.inl i => R n i j.2
    | Sum.inr ⟨i,p⟩ => X n i p j.2
  have Ub (n : ℕ) (j : J) : U n j ∈ Set.Icc (-M) M := by
    obtain ⟨j,k⟩ := j
    cases j with
    | inl i => exact abs_le.mp (RB n i k)
    | inr v => exact abs_le.mp (XB n v.1 v.2 k)
  obtain ⟨V,_,k,km,c⟩ := finite_coordinate_subsequence U (fun _ => -M) (fun _ => M) Ub
  exact six_class_varying_norm_convergent_le_twenty_five (fun n => T (k n))
    (fun n => axes (k n)) I (fun n => R (k n)) (fun i j => V (Sum.inl i,j))
    (fun n => X (k n)) (fun i p j => V (Sum.inr ⟨i,p⟩,j)) size
    (fun i j => c (Sum.inl i,j)) (fun i p j => c (Sum.inr ⟨i,p⟩,j))
    (fun n => unit (k n)) (fun n => long (k n))
    (fun n => r (k n)) (fun n => rPos (k n)) (rCv.comp km.tendsto_atTop)
    (fun n => cross (k n))

theorem determinant_coordinate_bound
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (v : I → ℝ) (hd : M.det ≠ 0)
    (hmax : ∀ i, |(M.updateCol i v).det|≤|M.det|) :
    ∃ x : I → ℝ, M *ᵥ x = v ∧ ∀ i, |x i|≤1 := by
  let x := M.det⁻¹ • Matrix.cramer M v
  refine ⟨x, ?_, ?_⟩
  · dsimp [x]
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · intro i
    change |M.det⁻¹ * (M.updateCol i v).det| ≤ 1
    rw [mul_comm, ← div_eq_mul_inv, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hd)).mpr (by simpa only [one_mul] using hmax i)


theorem bounded_basis_for_finite_vectors
    {I : Type*} [Fintype I] [DecidableEq I]
    (D : Finset (I → ℝ)) (B : Matrix I I ℝ)
    (hB : B.det ≠ 0) (hcol : ∀ j, (fun i => B i j) ∈ D) :
    ∃ M : Matrix I I ℝ, M.det ≠ 0 ∧ (∀ j, (fun i => M i j) ∈ D) ∧
      ∀ v ∈ D, ∃ x : I → ℝ, M *ᵥ x=v ∧ ∀ i, |x i|≤1 := by
  classical
  let colMatrix (s : I → {v : I → ℝ // v∈D}) : Matrix I I ℝ :=
    Matrix.of (fun i j => (s j).val i)
  let b : I → {v : I → ℝ // v∈D} := fun j => ⟨fun i => B i j, hcol j⟩
  have hb : colMatrix b=B := by ext i j; rfl
  obtain ⟨m,_,hm⟩ := (Finset.univ : Finset (I → {v : I → ℝ // v∈D})).exists_max_image
    (fun s => |(colMatrix s).det|) ⟨b,Finset.mem_univ _⟩
  have hD : (colMatrix m).det ≠ 0 := by
    intro h
    have H := hm b (Finset.mem_univ _)
    rw [hb,h,abs_zero] at H
    exact (not_le_of_gt (abs_pos.mpr hB)) H
  refine ⟨colMatrix m,hD,fun j => (m j).property, ?_⟩
  intro v hv
  apply determinant_coordinate_bound (colMatrix m) v hD
  intro j
  let s := Function.update m j ⟨v,hv⟩
  have hs : colMatrix s=(colMatrix m).updateCol j v := by
    ext i k
    by_cases h : k=j
    · subst k
      simp [s,colMatrix]
    · simp [s,colMatrix,Matrix.updateCol_ne h, Function.update_of_ne h]
  simpa only [hs] using hm s (Finset.mem_univ _)


theorem support_coordinates_of_linearMap
    {I : Type*} [Fintype I] (M : Matrix I I ℝ)
    (f : (I → ℝ) →ₗ[ℝ] ℝ) (x : I → ℝ) :
    f (M *ᵥ x)=∑ i, x i * f (fun j => M j i) := by
  rw [Matrix.mulVec_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : Mᵀ i = (fun j => M j i) := rfl
  simp only [op_smul_eq_smul, map_smul, smul_eq_mul, hi]

theorem bounded_coordinates_with_supports
    {I : Type*} [Fintype I] [DecidableEq I]
    (D : Finset (I → ℝ)) (B : Matrix I I ℝ)
    (hB : B.det ≠ 0) (hcol : ∀ j, (fun i => B i j) ∈ D) :
    ∃ C : {v : I → ℝ // v ∈ D} → I → ℝ,
      ∃ F : ((I → ℝ) →ₗ[ℝ] ℝ) → I → ℝ,
      (∀ v i, |C v i|≤1) ∧
      (∀ f, (∀ v ∈ D, |f v|≤1) → ∀ i, |F f i|≤1) ∧
      (∀ f v, f v.val = ∑ i, C v i * F f i) := by
  classical
  obtain ⟨M,_,hMc,hM⟩ := bounded_basis_for_finite_vectors D B hB hcol
  have hc (v : {v : I → ℝ // v ∈ D}) := hM v.val v.property
  choose C hCv hC using hc
  refine ⟨C,(fun f i => f (fun j => M j i)),hC, ?_, ?_⟩
  · exact fun f hf i => hf _ (hMc i)
  · intro f v
    rw [← hCv v, support_coordinates_of_linearMap]


theorem initial_basis_from_full_span
    {n : ℕ} (D : Finset (Fin n → ℝ))
    (hspan : Submodule.span ℝ (D : Set (Fin n → ℝ)) = ⊤) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det ≠ 0 ∧
      ∀ j, (fun i => B i j) ∈ D := by
  classical
  have hdim : Module.finrank ℝ (Submodule.span ℝ (D : Set (Fin n → ℝ)))=n := by
    rw [hspan, finrank_top, Module.finrank_pi]
    simp
  have hh := Submodule.exists_fun_fin_finrank_span_eq ℝ (D : Set (Fin n → ℝ))
  rw [hdim] at hh
  obtain ⟨v,hv,_,hli⟩ := hh
  have hv' : ∀ i, v i ∈ D := by simpa only [Finset.mem_coe] using hv
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => v j i)
  have hli' : LinearIndependent ℝ B.col := hli
  exact ⟨B,(B.isUnit_iff_isUnit_det.mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hli')).ne_zero,hv'⟩


/-- A finite set of vectors in the unit ball admits a chart whose axes
are in the ball and whose coordinates on those vectors lie in [-1,1]. -/
theorem chart_for_finite_unit_ball_vectors
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (S : Finset E) (SB : ∀ x∈S, ‖x‖≤1) :
    ∃ T : (Fin 3 → ℝ) →ₗ[ℝ] E, (∀ i, ‖T (Pi.single i 1)‖≤1) ∧
      ∀ x∈S, ∃ c : Fin 3 → ℝ, T c=x ∧ ∀ i, |c i|≤1 := by
  classical
  let B := (Module.finBasis ℝ E).reindex (finCongr dim)
  let ξ (i : Fin 3) := (1+‖B i‖)⁻¹
  have xiPos (i : Fin 3) : 0<ξ i := inv_pos.mpr (by linarith [norm_nonneg (B i)])
  let U := S ∪ Finset.univ.image (fun i => ξ i • B i)
  have UB (x) (hx : x∈U) : ‖x‖≤1 := by
    rcases Finset.mem_union.mp hx with hS|hB
    · exact SB x hS
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (xiPos i)]
      change (1+‖B i‖)⁻¹ * ‖B i‖≤1
      rw [←div_eq_inv_mul]
      exact (div_le_iff₀ (by linarith [norm_nonneg (B i)])).mpr (by linarith)
  let D := U.image B.equivFun
  have coordAx (i : Fin 3) : B.equivFun (ξ i • B i)=ξ i • Pi.single i 1 := by
    rw [map_smul]
    congr 1
    ext j
    simp [Module.Basis.equivFun_self,Pi.single_apply,eq_comm]
  have ax (i : Fin 3) : Pi.single i (1:ℝ)∈Submodule.span ℝ (D : Set (Fin 3 → ℝ)) := by
    have mem : B.equivFun (ξ i • B i)∈D := Finset.mem_image.mpr
      ⟨_,Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)),rfl⟩
    have inside : B.equivFun (ξ i • B i)∈Submodule.span ℝ (D : Set (Fin 3→ℝ)) :=
      Submodule.subset_span mem
    rw [coordAx] at inside
    have H := (Submodule.span ℝ (D : Set (Fin 3→ℝ))).smul_mem (ξ i)⁻¹ inside
    rwa [smul_smul,inv_mul_cancel₀ (xiPos i).ne',one_smul] at H
  have span : Submodule.span ℝ (D : Set (Fin 3→ℝ))=⊤ := by
    apply top_unique
    intro z _
    have eq : (∑ i : Fin 3, z i • Pi.single i (1:ℝ))=z := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
    rw [←eq]
    exact (Submodule.span ℝ (D : Set (Fin 3→ℝ))).sum_mem
      (fun i _ => (Submodule.span ℝ (D : Set (Fin 3→ℝ))).smul_mem (z i) (ax i))
  obtain ⟨C,Cdet,CD⟩ := initial_basis_from_full_span D span
  obtain ⟨M,_,MD,coords⟩ := bounded_basis_for_finite_vectors D C Cdet CD
  let T := B.equivFun.symm.toLinearMap.comp M.mulVecLin
  refine ⟨T,?_,?_⟩
  · intro i
    obtain ⟨x,hx,H⟩ := Finset.mem_image.mp (MD i)
    have eq : T (Pi.single i 1)=x := by
      change B.equivFun.symm (M *ᵥ Pi.single i 1)=x
      change B.equivFun x=M.col i at H
      rw [Matrix.mulVec_single_one,←H]
      exact B.equivFun.symm_apply_apply x
    exact eq.symm ▸ UB x hx
  · intro x hx
    have inside : B.equivFun x∈D := Finset.mem_image.mpr
      ⟨x,Finset.mem_union.mpr (Or.inl hx),rfl⟩
    obtain ⟨c,H,cB⟩ := coords _ inside
    refine ⟨c,?_,cB⟩
    change B.equivFun.symm (M *ᵥ c)=x
    rw [H,LinearEquiv.symm_apply_apply]


/-- The complete six-class large-ratio sequence branch, for arbitrary
three-dimensional norms and fixed class sizes at most six. -/
theorem six_class_varying_norm_sequence_le_twenty_five
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    [∀ n, FiniteDimensional ℝ (E n)] (dim : ∀ n, Module.finrank ℝ (E n)=3)
    (I : Fin 6 → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (R : ∀ n, Fin 6 → E n) (X : ∀ n i, I i → E n)
    (size : ∀ i, Fintype.card (I i)≤6)
    (RB : ∀ n i, ‖R n i‖≤1) (XB : ∀ n i (p : I i), ‖X n i p‖≤1)
    (unit : ∀ n i (p q : I i), p≠q → ‖X n i p-X n i q‖=1)
    (long : ∀ n i j, i≠j → ‖R n i-R n j‖=1)
    (r : ℕ → ℝ) (rPos : ∀ n,0<r n) (rCv : Tendsto r atTop (𝓝 0))
    (cross : ∀ n i j, i≠j → ∀ p : I i, ∀ q : I j,
      ‖(R n i-R n j)+r n • (X n i p-X n j q)‖=1) :
    ∑ i,Fintype.card (I i)≤25 := by
  classical
  let J := Σ i : Fin 6, I i
  let S (n : ℕ) : Finset (E n) := Finset.univ.image (R n) ∪
    Finset.univ.image (fun p : J => X n p.1 p.2)
  have SB (n) (x : E n) (h : x∈S n) : ‖x‖≤1 := by
    rcases Finset.mem_union.mp h with H|H
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp H
      exact RB n i
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp H
      exact XB n _ _
  have charts (n : ℕ) := chart_for_finite_unit_ball_vectors (dim n) (S n) (SB n)
  choose T axes fit using charts
  have chooseR (n : ℕ) (i : Fin 6) : ∃ v : Fin 3 → ℝ, T n v=R n i ∧ ∀ k, |v k|≤1 :=
    fit n _ (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  have chooseX (n : ℕ) (i : Fin 6) (p : I i) : ∃ v : Fin 3 → ℝ, T n v=X n i p ∧ ∀ k, |v k|≤1 :=
    fit n _ (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨i,p⟩,Finset.mem_univ _,rfl⟩)))
  choose RC rMap rcBound using chooseR
  choose XC xMap xcBound using chooseX
  exact six_class_varying_norm_bounded_le_twenty_five T axes I RC XC size 1 rcBound xcBound
    (fun n i p q ne => by simpa only [map_sub,xMap] using unit n i p q ne)
    (fun n i j ne => by simpa only [map_sub,rMap] using long n i j ne)
    r rPos rCv (fun n i j ne p q => by
      simpa only [map_add,map_smul,map_sub,rMap,xMap] using cross n i j ne p q)


/-- A labeled configuration with all short lengths scaled to one in
offset coordinates, and with unscaled long length one. -/
structure SixClassConfig (s : Fin 6 → Fin 6) where
  E : Type
  [normed : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  dim : Module.finrank ℝ E=3
  r : ℝ
  rPos : 0<r
  R : Fin 6 → E
  X : ∀ i : Fin 6, Fin ((s i).val+1) → E
  RB : ∀ i, ‖R i‖≤1
  XB : ∀ i p, ‖X i p‖≤1
  unit : ∀ i (p q : Fin ((s i).val+1)), p≠q → ‖X i p-X i q‖=1
  long : ∀ i j, i≠j → ‖R i-R j‖=1
  cross : ∀ i j, i≠j → ∀ p : Fin ((s i).val+1), ∀ q : Fin ((s j).val+1),
    ‖(R i-R j)+r • (X i p-X j q)‖=1

attribute [instance] SixClassConfig.normed SixClassConfig.space SixClassConfig.finite

theorem six_class_profile_has_uniform_threshold (s : Fin 6 → Fin 6) :
    ∃ ε : ℝ, 0<ε ∧ ∀ C : SixClassConfig s, C.r<ε →
      ∑ i : Fin 6, ((s i).val+1)≤25 := by
  classical
  by_contra! N
  have each (n : ℕ) : ∃ C : SixClassConfig s, C.r<1/((n:ℝ)+1) ∧
      25<∑ i : Fin 6, ((s i).val+1) := N _ (by positivity)
  choose C small bad using each
  have rCv : Tendsto (fun n => (C n).r) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (C n).rPos.le) (fun n => (small n).le) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0))
  let I (i : Fin 6) := Fin ((s i).val+1)
  have size (i : Fin 6) : Fintype.card (I i)≤6 := by
    simp only [I,Fintype.card_fin]
    omega
  let e (n : ℕ) := (C n).E
  letI (n : ℕ) : NormedAddCommGroup (e n) := (C n).normed
  letI (n : ℕ) : NormedSpace ℝ (e n) := (C n).space
  letI (n : ℕ) : FiniteDimensional ℝ (e n) := (C n).finite
  have H := six_class_varying_norm_sequence_le_twenty_five (E := e) (fun n => (C n).dim)
    I (fun n => (C n).R) (fun n => (C n).X) size
    (fun n => (C n).RB) (fun n => (C n).XB) (fun n => (C n).unit) (fun n => (C n).long)
    (fun n => (C n).r) (fun n => (C n).rPos) rCv (fun n => (C n).cross)
  exact (not_le_of_gt (bad 0)) (by simpa [I] using H)

/-- One positive threshold works for all six-class size profiles and
all 3D real norms. -/
theorem six_class_sizes_at_most_six_uniform_threshold :
    ∃ ε : ℝ, 0<ε ∧ ∀ (s : Fin 6 → Fin 6) (C : SixClassConfig s), C.r<ε →
      ∑ i : Fin 6, ((s i).val+1)≤25 := by
  classical
  choose ε ep H using six_class_profile_has_uniform_threshold
  obtain ⟨j,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 6 → Fin 6))
    ε Finset.univ_nonempty
  exact ⟨ε j,ep j,fun s C h => H s C (h.trans_le (least s (Finset.mem_univ _)))⟩


/-- For sufficiently large ratios, a 3D two-distance configuration with
exactly six nonempty short classes of size at most six has at most 25
points. This version takes the actual point coordinates. -/
theorem six_short_classes_large_ratio_le_twenty_five :
    ∃ ε : ℝ, 0<ε ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E=3 →
      ∀ (s : Fin 6 → Fin 6) (Z : ∀ i : Fin 6, Fin ((s i).val+1) → E)
       (r : ℝ), 0<r → r<ε →
       (∀ i (p q : Fin ((s i).val+1)), p≠q → ‖Z i p-Z i q‖=r) →
       (∀ i j, i≠j → ∀ p q, ‖Z i p-Z j q‖=1) →
       ∑ i : Fin 6, ((s i).val+1)≤25 := by
  obtain ⟨ε,ep,H⟩ := six_class_sizes_at_most_six_uniform_threshold
  refine ⟨ε,ep,?_⟩
  intro E _ _ _ dim s Z r rp small short long
  let R (i : Fin 6) := Z i 0-Z 0 0
  let X (i : Fin 6) (p : Fin ((s i).val+1)) := r⁻¹ • (Z i p-Z i 0)
  have RB (i : Fin 6) : ‖R i‖≤1 := by
    by_cases h : i=0
    · subst i; simp [R]
    · exact (long i 0 h 0 0).le
  have XB (i : Fin 6) (p : Fin ((s i).val+1)) : ‖X i p‖≤1 := by
    by_cases h : p=0
    · subst p; simp [X]
    · change ‖r⁻¹ • (Z i p-Z i 0)‖≤1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),short i p 0 h,
        inv_mul_cancel₀ rp.ne']
  have XU (i : Fin 6) (p q : Fin ((s i).val+1)) (ne : p≠q) : ‖X i p-X i q‖=1 := by
    have EQ : X i p-X i q=r⁻¹ • (Z i p-Z i q) := by dsimp [X]; module
    rw [EQ,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),short i p q ne,
      inv_mul_cancel₀ rp.ne']
  have RL (i j : Fin 6) (ne : i≠j) : ‖R i-R j‖=1 := by
    have EQ : R i-R j=Z i 0-Z j 0 := by dsimp [R]; abel
    rw [EQ]
    exact long i j ne 0 0
  have C (i j : Fin 6) (ne : i≠j) (p : Fin ((s i).val+1)) (q : Fin ((s j).val+1)) :
      ‖(R i-R j)+r • (X i p-X j q)‖=1 := by
    have EQ : (R i-R j)+r • (X i p-X j q)=Z i p-Z j q := by
      dsimp [R,X]
      rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ rp.ne',one_smul,one_smul]
      abel
    rw [EQ]
    exact long i j ne p q
  let A : SixClassConfig s :=
    { E := E
      dim := dim
      r := r
      rPos := rp
      R := R
      X := X
      RB := RB
      XB := XB
      unit := XU
      long := RL
      cross := C }
  exact H s A small

end SWSix
end TruthMines.FewDistances.LargeRatio
