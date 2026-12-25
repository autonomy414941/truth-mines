module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Projection
public import TruthMines.Results.ModularIsomorphismVarieties.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Frobenius Invariance, `ZMod 2` Descent, and Point-Count Obstruction

Over every field `F` of characteristic `2` and every `r ≥ 1`, this file proves that
`variety (shiftedQuad 1)` contains no `r`-dimensional `F`-linear subspace while
`variety (shiftedQuad 0)` contains the coordinate `r`-plane `hyperbolicSubspace`:

1. Polarization of `shiftedQuad k` and `cubicForm` shows any `r`-dimensional subspace
   `L ⊆ variety (shiftedQuad k)` is Lagrangian for `sympForm` and closed under `coordSq`.
2. Pivot projection yields a basis of `L` fixed by `coordSq`, hence with entries in `{0, 1}`.
3. Lifting along `ZMod.castHom (dvd_refl 2) F : ZMod 2 →+* F` gives an `r`-dimensional
   `shiftedQuad k`-isotropic subspace over `ZMod 2`.
4. Over `ZMod 2`, any `shiftedQuad k` with an `r`-dimensional isotropic subspace has
   `2 ^ (2 * r - 1) + 2 ^ (r - 1)` zeros, contradicting `2 ^ (2 * r - 1) - 2 ^ (r - 1)` for `k = 1`.
-/

set_option autoImplicit false

@[expose] public section


namespace TruthMines.Results.ModularIsomorphismVarieties

open scoped BigOperators CharTwo

/-! ## Characteristic-2 polarization identities -/

theorem shiftedQuad_add {F : Type*} [CommRing F] [CharP F 2] {r : ℕ}
    (k : ℕ) (u v : PairVec F r) :
    shiftedQuad k (u + v) = shiftedQuad k u + shiftedQuad k v + sympForm u v := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  unfold shiftedQuad hyperbolicQuad sympForm
  have hSq :
      (∑ i : Fin r,
          if i.val < k then
            (u (Sum.inl i) + v (Sum.inl i)) ^ 2 + (u (Sum.inr i) + v (Sum.inr i)) ^ 2
          else 0) =
        (∑ i : Fin r, if i.val < k then (u (Sum.inl i)) ^ 2 + (u (Sum.inr i)) ^ 2 else 0) +
          (∑ i : Fin r, if i.val < k then (v (Sum.inl i)) ^ 2 + (v (Sum.inr i)) ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceIte]
      calc (u (Sum.inl i) + v (Sum.inl i)) ^ 2 + (u (Sum.inr i) + v (Sum.inr i)) ^ 2
          = (u (Sum.inl i)) ^ 2 + (u (Sum.inr i)) ^ 2 +
              ((v (Sum.inl i)) ^ 2 + (v (Sum.inr i)) ^ 2) +
              2 * (u (Sum.inl i) * v (Sum.inl i) + u (Sum.inr i) * v (Sum.inr i)) := by ring
        _ = (u (Sum.inl i)) ^ 2 + (u (Sum.inr i)) ^ 2 +
              ((v (Sum.inl i)) ^ 2 + (v (Sum.inr i)) ^ 2) := by rw [h2]; ring
    · simp [hi]
  have hCross :
      (∑ i : Fin r, (u (Sum.inl i) + v (Sum.inl i)) * (u (Sum.inr i) + v (Sum.inr i))) =
        (∑ i : Fin r, u (Sum.inl i) * u (Sum.inr i)) +
          (∑ i : Fin r, v (Sum.inl i) * v (Sum.inr i)) +
          ∑ i : Fin r, (u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Pi.add_apply]
  rw [hSq, hCross]; ring

theorem cubicForm_add_smul {F : Type*} [CommRing F] [CharP F 2] {r : ℕ}
    (u v : PairVec F r) (t : F) :
    cubicForm (u + t • v) =
      cubicForm u + t * sympForm (coordSq u) v + t ^ 2 * sympForm (coordSq v) u +
        t ^ 3 * cubicForm v := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  unfold cubicForm sympForm coordSq
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  set a := u (Sum.inl i); set b := u (Sum.inr i)
  set c := v (Sum.inl i); set d := v (Sum.inr i)
  calc (a + t * c) * (b + t * d) * (a + t * c + (b + t * d))
      = a * b * (a + b) + t * (a ^ 2 * d + b ^ 2 * c) + t ^ 2 * (c ^ 2 * b + d ^ 2 * a) +
          t ^ 3 * (c * d * (c + d)) +
          2 * (t * (a * b * c + a * b * d) + t ^ 2 * (a * c * d + b * c * d)) := by ring
    _ = a * b * (a + b) + t * (a ^ 2 * d + b ^ 2 * c) + t ^ 2 * (c ^ 2 * b + d ^ 2 * a) +
          t ^ 3 * (c * d * (c + d)) := by rw [h2]; ring

/-! ## Symplectic pairing and nondegeneracy -/

private theorem pi_eq_sum_single {F : Type*} [Semiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → F) : v = ∑ i : ι, v i • Pi.single i (1 : F) := by
  funext idx
  rw [Finset.sum_apply, Finset.sum_eq_single idx]
  · simp
  · intro i _ hij; simp [hij]
  · exact fun hAbs => absurd (Finset.mem_univ idx) hAbs

/-- Linear map viewing `w : PairVec F r` as the linear functional `v ↦ sympForm w v` on `L`. -/
def sympRestrict {F : Type*} [CommSemiring F] {r : ℕ}
    (L : Submodule F (PairVec F r)) : PairVec F r →ₗ[F] Module.Dual F L where
  toFun w :=
    { toFun := fun v => sympForm w v.1
      map_add' := fun u v => by
        unfold sympForm; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c v => by
        unfold sympForm; rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring }
  map_add' wLeft wRight := by
    ext v; change sympForm (wLeft + wRight) v.1 = sympForm wLeft v.1 + sympForm wRight v.1
    unfold sympForm; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  map_smul' c w := by
    ext v; change sympForm (c • w) v.1 = c * sympForm w v.1
    unfold sympForm; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Symplectic orthogonal complement `{w | ∀ v ∈ L, sympForm w v = 0}`. -/
def sympOrth {F : Type*} [CommSemiring F] {r : ℕ}
    (L : Submodule F (PairVec F r)) : Submodule F (PairVec F r) :=
  LinearMap.ker (sympRestrict L)

theorem mem_sympOrth {F : Type*} [CommSemiring F] {r : ℕ}
    {L : Submodule F (PairVec F r)} {w : PairVec F r} :
    w ∈ sympOrth L ↔ ∀ v ∈ L, sympForm w v = 0 := by
  constructor
  · intro hw v hv; simpa [sympRestrict] using LinearMap.congr_fun hw ⟨v, hv⟩
  · intro hw; change sympRestrict L w = 0; ext v; simpa [sympRestrict] using hw v.1 v.2

theorem sympRestrict_surjective {F : Type*} [Field F] {r : ℕ}
    (L : Submodule F (PairVec F r)) : Function.Surjective (sympRestrict L) := by
  obtain ⟨proj, hProj⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
  intro g
  let extFunc : Module.Dual F (PairVec F r) := g.comp proj
  let w : PairVec F r
    | Sum.inl i => extFunc (Pi.single (Sum.inr i) 1)
    | Sum.inr i => extFunc (Pi.single (Sum.inl i) 1)
  refine ⟨w, ?_⟩
  ext v
  change sympForm w v.1 = g v
  have hApply : extFunc v.1 = g v := by
    change g (proj (L.subtype v)) = g v
    rw [show proj (L.subtype v) = (proj.comp L.subtype) v from rfl, hProj, LinearMap.id_apply]
  rw [← hApply]
  conv_rhs => rw [pi_eq_sum_single v.1]
  rw [map_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  dsimp [w]; ring

theorem finrank_pairVec {F : Type*} [Field F] (r : ℕ) :
    Module.finrank F (PairVec F r) = 2 * r := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]; omega

theorem finrank_sympOrth_add {F : Type*} [Field F] {r : ℕ}
    (L : Submodule F (PairVec F r)) :
    Module.finrank F (sympOrth L) + Module.finrank F L = 2 * r := by
  have hRank := LinearMap.finrank_range_add_finrank_ker (sympRestrict L)
  rw [LinearMap.range_eq_top.mpr (sympRestrict_surjective L), finrank_top,
    Subspace.dual_finrank_eq, finrank_pairVec] at hRank
  change Module.finrank F (LinearMap.ker (sympRestrict L)) + Module.finrank F L = 2 * r
  omega

theorem sympOrth_eq_self_of_isotropic {F : Type*} [Field F] {r : ℕ}
    {L : Submodule F (PairVec F r)} (hDim : Module.finrank F L = r)
    (hIso : ∀ u ∈ L, ∀ v ∈ L, sympForm u v = 0) : sympOrth L = L := by
  have hLe : L ≤ sympOrth L := fun u hu => mem_sympOrth.mpr (hIso u hu)
  have hAdd := finrank_sympOrth_add L
  exact (Submodule.eq_of_le_of_finrank_eq hLe (by omega)).symm

/-! ## Coordinatewise squaring invariance -/

theorem coordSq_mem_of_isotropic {F : Type*} [Field F] [CharP F 2] {r k : ℕ}
    {L : Submodule F (PairVec F r)} (hDim : Module.finrank F L = r)
    (hSub : ∀ u ∈ L, shiftedQuad k u = 0 ∧ cubicForm u = 0) :
    ∀ u ∈ L, coordSq u ∈ L := by
  have hIso : ∀ u ∈ L, ∀ v ∈ L, sympForm u v = 0 := by
    intro u hu v hv
    have hSum := (hSub (u + v) (L.add_mem hu hv)).1
    rwa [shiftedQuad_add, (hSub u hu).1, (hSub v hv).1, zero_add, zero_add] at hSum
  have hOrth : sympOrth L = L := sympOrth_eq_self_of_isotropic hDim hIso
  intro u hu
  by_cases hBig : ∃ t : F, t ≠ 0 ∧ t ≠ 1
  · obtain ⟨t, htZero, htOne⟩ := hBig
    rw [← hOrth, mem_sympOrth]
    intro v hv
    have hOne := (hSub (u + (1 : F) • v) (L.add_mem hu (L.smul_mem 1 hv))).2
    have hScale := (hSub (u + t • v) (L.add_mem hu (L.smul_mem t hv))).2
    rw [cubicForm_add_smul, (hSub u hu).2, (hSub v hv).2] at hOne hScale
    simp only [zero_add, one_mul, one_pow, mul_zero, add_zero] at hOne
    simp only [zero_add, mul_zero, add_zero] at hScale
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have hElim : t * (t + 1) * sympForm (coordSq u) v = 0 := by
      calc t * (t + 1) * sympForm (coordSq u) v
          = t ^ 2 * (sympForm (coordSq u) v + sympForm (coordSq v) u) +
              (t * sympForm (coordSq u) v + t ^ 2 * sympForm (coordSq v) u) -
              2 * (t ^ 2 * sympForm (coordSq v) u) := by ring
        _ = 0 := by rw [hOne, hScale, h2]; ring
    have hCoeff : t * (t + 1) ≠ 0 :=
      mul_ne_zero htZero fun hEq => htOne (CharTwo.add_eq_zero.mp hEq)
    exact (mul_eq_zero.mp hElim).resolve_left hCoeff
  · have hSqEq : coordSq u = u := by
      funext idx; dsimp [coordSq]
      by_cases hZero : u idx = 0
      · simp [hZero]
      · by_cases hOne : u idx = 1
        · simp [hOne]
        · exact absurd ⟨u idx, hZero, hOne⟩ hBig
    rwa [hSqEq]

/-! ## Pivot basis selection and descent to `ZMod 2` -/

theorem exists_pivot_proj_bijective {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule F (ι → F)) :
    ∃ J : Finset ι, J.card = Module.finrank F L ∧
      Function.Bijective (fun u : L => fun j : J => u.1 j.1) := by
  let ev : ι → Module.Dual F L := fun i => (LinearMap.proj i).comp L.subtype
  have hSpanTop : Submodule.span F (Set.range ev) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨proj, hProj⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
    let extFunc : Module.Dual F (ι → F) := g.comp proj
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i => extFunc (Pi.single i 1), ?_⟩
    ext u
    rw [LinearMap.coe_sum, Finset.sum_apply]
    have hApply : extFunc u.1 = g u := by
      change g (proj (L.subtype u)) = g u
      rw [show proj (L.subtype u) = (proj.comp L.subtype) u from rfl, hProj, LinearMap.id_apply]
    rw [← hApply]
    conv_rhs => rw [pi_eq_sum_single u.1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.smul_apply, smul_eq_mul, ev, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.coe_subtype, map_smul]; ring
  obtain ⟨κ, emb, hEmbInj, hEmbSpan, hEmbLi⟩ := exists_linearIndependent' F ev
  have : Finite κ := Finite.of_injective emb hEmbInj
  have : Fintype κ := Fintype.ofFinite κ
  let J : Finset ι := Finset.univ.image emb
  let idxEquiv : κ ≃ J :=
    Equiv.ofBijective (fun a => ⟨emb a, Finset.mem_image_of_mem emb (Finset.mem_univ a)⟩)
      ⟨fun a b hEq => hEmbInj (congrArg Subtype.val hEq), fun j => by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp j.2; exact ⟨a, Subtype.ext ha⟩⟩
  have hEvComp : (ev ∘ Subtype.val : J → Module.Dual F L) = (ev ∘ emb) ∘ idxEquiv.symm := by
    funext j; simp only [Function.comp_apply]
    have hVal : emb (idxEquiv.symm j) = j.1 := congrArg Subtype.val (idxEquiv.apply_symm_apply j)
    rw [hVal]
  have hLiJ : LinearIndependent F (ev ∘ Subtype.val : J → Module.Dual F L) := by
    rw [hEvComp]; exact hEmbLi.comp idxEquiv.symm idxEquiv.symm.injective
  have hSpanJ : Submodule.span F (Set.range (ev ∘ Subtype.val : J → Module.Dual F L)) = ⊤ := by
    rw [hEvComp, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hEmbSpan, hSpanTop]
  have hCardJ : J.card = Module.finrank F L := by
    have hSpanCard := finrank_span_eq_card hLiJ
    rw [hSpanJ, finrank_top, Fintype.card_coe, Subspace.dual_finrank_eq] at hSpanCard
    exact hSpanCard.symm
  let projMap : L →ₗ[F] (J → F) := ⟨⟨fun u j => u.1 j.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hInj : Function.Injective projMap := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hAllZero : ∀ g : Module.Dual F L, g u = 0 := fun g => by
      obtain ⟨coeff, rfl⟩ :=
        (Submodule.mem_span_range_iff_exists_fun F).mp (hSpanJ.symm ▸ Submodule.mem_top (x := g))
      rw [LinearMap.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ => by
        have hj : u.1 j.1 = 0 := congrFun hu j
        simp [ev, hj]
    exact Subtype.ext (funext fun i => hAllZero (ev i))
  have hDimEq : Module.finrank F L = Module.finrank F (J → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hCardJ]
  exact ⟨J, hCardJ, hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDimEq).mp hInj⟩

theorem exists_zmod2_isotropic_subspace {F : Type*} [Field F] [CharP F 2] {r k : ℕ}
    {L : Submodule F (PairVec F r)} (hDim : Module.finrank F L = r)
    (hSub : ∀ u ∈ L, shiftedQuad k u = 0 ∧ cubicForm u = 0) :
    ∃ subBase : Submodule (ZMod 2) (PairVec (ZMod 2) r),
      Module.finrank (ZMod 2) subBase = r ∧ ∀ u ∈ subBase, shiftedQuad k u = 0 := by
  classical
  obtain ⟨J, hCardJ, hBij⟩ := exists_pivot_proj_bijective L
  let projMap : L →ₗ[F] (J → F) := ⟨⟨fun u j => u.1 j.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let projEquiv : L ≃ₗ[F] (J → F) := LinearEquiv.ofBijective projMap hBij
  let basisVec : J → L := fun j => projEquiv.symm (Pi.single j 1)
  have hBasisCoord : ∀ j jOther : J,
      (basisVec j).1 jOther.1 = Pi.single (M := fun _ => F) j (1 : F) jOther :=
    fun j jOther => congrFun (projEquiv.apply_symm_apply (Pi.single (M := fun _ => F) j 1)) jOther
  have hBasisIdem : ∀ (j : J) (idx : Fin r ⊕ Fin r),
      (basisVec j).1 idx = 0 ∨ (basisVec j).1 idx = 1 := by
    intro j idx
    let sqVec : L := ⟨coordSq (basisVec j).1, coordSq_mem_of_isotropic hDim hSub _ (basisVec j).2⟩
    have hProjEq : projEquiv sqVec = projEquiv (basisVec j) := by
      funext jOther
      change ((basisVec j).1 jOther.1) ^ 2 = (basisVec j).1 jOther.1
      rw [hBasisCoord j jOther]
      by_cases hSame : jOther = j <;> simp [hSame]
    have hEntry : ((basisVec j).1 idx) ^ 2 = (basisVec j).1 idx :=
      congrFun (congrArg Subtype.val (projEquiv.injective hProjEq)) idx
    have hMul : (basisVec j).1 idx * ((basisVec j).1 idx - 1) = 0 := by
      rw [mul_sub, mul_one, ← sq, hEntry, sub_self]
    exact (mul_eq_zero.mp hMul).imp id sub_eq_zero.mp
  let cast2 : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  let liftBasis : J → PairVec (ZMod 2) r := fun j idx => if (basisVec j).1 idx = 0 then 0 else 1
  have hCastLift : ∀ (j : J) (idx : Fin r ⊕ Fin r), cast2 (liftBasis j idx) = (basisVec j).1 idx := by
    intro j idx; dsimp [liftBasis]
    rcases hBasisIdem j idx with hZero | hOne
    · simp [hZero]
    · simp [hOne]
  have hLiftCoord : ∀ j jOther : J,
      liftBasis j jOther.1 = Pi.single (M := fun _ => ZMod 2) j (1 : ZMod 2) jOther := by
    intro j jOther
    apply cast2.injective
    rw [hCastLift, hBasisCoord]
    by_cases hSame : jOther = j <;> simp [hSame]
  have hLiftLi : LinearIndependent (ZMod 2) liftBasis := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hSum jOther
    have hEval := congrFun hSum jOther.1
    rw [Finset.sum_apply, Finset.sum_eq_single jOther] at hEval
    · simpa [Pi.smul_apply, smul_eq_mul, hLiftCoord] using hEval
    · intro j _ hj; simp [Pi.smul_apply, smul_eq_mul, hLiftCoord, Ne.symm hj]
    · exact fun hAbs => absurd (Finset.mem_univ jOther) hAbs
  refine ⟨Submodule.span (ZMod 2) (Set.range liftBasis), ?_, ?_⟩
  · have hDimSpan := finrank_span_eq_card hLiftLi
    rwa [Fintype.card_coe, hCardJ, hDim] at hDimSpan
  · intro u hu
    obtain ⟨coeff, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hu
    let uLift : PairVec F r := ∑ j : J, cast2 (coeff j) • (basisVec j).1
    have hLiftMem : uLift ∈ L := L.sum_mem fun j _ => L.smul_mem _ (basisVec j).2
    have hComp : cast2 ∘ (∑ j : J, coeff j • liftBasis j) = uLift := by
      funext idx
      simp only [Function.comp_apply, uLift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        map_sum, map_mul, hCastLift]
    apply cast2.injective
    rw [map_shiftedQuad, hComp, (hSub uLift hLiftMem).1, map_zero]

/-! ## Exact zero counts over `ZMod 2` and non-existence of half-dimensional subspaces -/

private theorem two_mul_pow_pred {n : ℕ} (hn : 1 ≤ n) : 2 * 2 ^ (n - 1) = 2 ^ n := by
  rw [← Nat.pow_succ']; exact congrArg (2 ^ ·) (by omega)

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_add_one_eq_zero_iff (x : ZMod 2) : x + 1 = 0 ↔ x ≠ 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private def splitLastEquiv (r : ℕ) :
    PairVec (ZMod 2) (r + 1) ≃ PairVec (ZMod 2) r × (ZMod 2 × ZMod 2) where
  toFun v :=
    (fun idx => match idx with | Sum.inl i => v (Sum.inl i.castSucc) | Sum.inr i => v (Sum.inr i.castSucc),
      (v (Sum.inl (Fin.last r)), v (Sum.inr (Fin.last r))))
  invFun p
    | Sum.inl i => Fin.lastCases p.2.1 (fun j => p.1 (Sum.inl j)) i
    | Sum.inr i => Fin.lastCases p.2.2 (fun j => p.1 (Sum.inr j)) i
  left_inv v := by
    funext idx
    cases idx with
    | inl i => exact Fin.lastCases (by simp) (fun j => by simp) i
    | inr i => exact Fin.lastCases (by simp) (fun j => by simp) i
  right_inv := fun ⟨w, a, b⟩ =>
    Prod.ext (funext fun idx => by cases idx <;> simp) (Prod.ext (by simp) (by simp))

private theorem shiftedQuad_one_splitLast {r : ℕ} (hr : 1 ≤ r)
    (w : PairVec (ZMod 2) r) (a b : ZMod 2) :
    shiftedQuad 1 ((splitLastEquiv r).symm (w, (a, b))) = shiftedQuad 1 w + a * b := by
  unfold shiftedQuad hyperbolicQuad
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hLastNotLt : ¬ (Fin.last r).val < 1 := by simp only [Fin.val_last]; omega
  simp only [splitLastEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, Fin.lastCases_last,
    Fin.val_castSucc, hLastNotLt, ↓reduceIte, add_zero]
  ring

theorem card_zmod2_ellipticQuad_zero (r : ℕ) (hr : 1 ≤ r) :
    (Finset.univ.filter fun v : PairVec (ZMod 2) r => shiftedQuad 1 v = 0).card =
      2 ^ (2 * r - 1) - 2 ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    trans (Finset.univ.filter fun p : PairVec (ZMod 2) m × (ZMod 2 × ZMod 2) =>
        shiftedQuad 1 p.1 + p.2.1 * p.2.2 = 0).card
    · refine Finset.card_bij (fun v _ => splitLastEquiv m v) ?_
        (fun _ _ _ _ hEq => (splitLastEquiv m).injective hEq) ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have hEq := shiftedQuad_one_splitLast hm (splitLastEquiv m v).1
          (splitLastEquiv m v).2.1 (splitLastEquiv m v).2.2
        rw [Equiv.symm_apply_apply] at hEq; rw [← hEq, hv]
      · rintro ⟨w, a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(splitLastEquiv m).symm (w, a, b), ?_, (splitLastEquiv m).apply_symm_apply _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, shiftedQuad_one_splitLast hm, hp]
    let zCount := (Finset.univ.filter fun w : PairVec (ZMod 2) m => shiftedQuad 1 w = 0).card
    have hNonzeroCard :
        (Finset.univ.filter fun w : PairVec (ZMod 2) m => shiftedQuad 1 w ≠ 0).card =
          2 ^ (2 * m) - zCount := by
      have hTotal :
          zCount + (Finset.univ.filter fun w : PairVec (ZMod 2) m => shiftedQuad 1 w ≠ 0).card =
          (Finset.univ : Finset (PairVec (ZMod 2) m)).card := by
        simpa [zCount] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (PairVec (ZMod 2) m))) (p := fun w => shiftedQuad 1 w = 0)
      have hUniv : (Finset.univ : Finset (PairVec (ZMod 2) m)).card = 2 ^ (2 * m) := by
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_sum, Fintype.card_fin,
          show m + m = 2 * m by omega]
      omega
    have hFiberSum :
        (Finset.univ.filter fun p : PairVec (ZMod 2) m × (ZMod 2 × ZMod 2) =>
            shiftedQuad 1 p.1 + p.2.1 * p.2.2 = 0).card =
          ∑ ab : ZMod 2 × ZMod 2,
            (Finset.univ.filter fun w : PairVec (ZMod 2) m =>
              shiftedQuad 1 w + ab.1 * ab.2 = 0).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
    rw [hFiberSum, Fintype.sum_prod_type]
    have hSum2 : ∀ f : ZMod 2 → ℕ, ∑ x : ZMod 2, f x = f 0 + f 1 := fun f => Fin.sum_univ_two f
    simp only [hSum2, zero_mul, mul_zero, one_mul, add_zero, zmod2_add_one_eq_zero_iff]
    change zCount + zCount + (zCount +
      (Finset.univ.filter fun w : PairVec (ZMod 2) m => shiftedQuad 1 w ≠ 0).card) =
      2 ^ (2 * (m + 1) - 1) - 2 ^ (m + 1 - 1)
    rw [hNonzeroCard]
    have hPowSmall : 2 ^ (m - 1) ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hPowTwice : 2 * 2 ^ (2 * m - 1) = 2 ^ (2 * m) := two_mul_pow_pred (by omega)
    have hPowMid : 2 * 2 ^ (m - 1) = 2 ^ m := two_mul_pow_pred hm
    have hPowNext : 2 ^ (2 * (m + 1) - 1) = 2 * 2 ^ (2 * m) := by
      rw [← Nat.pow_succ']; exact congrArg (2 ^ ·) (by omega)
    have hZ : zCount = 2 ^ (2 * m - 1) - 2 ^ (m - 1) := ih
    rw [show m + 1 - 1 = m by omega, hPowNext, hZ]; omega

private theorem card_zmod2_linear_fiber {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [DecidableEq V]
    (lin : V →ₗ[ZMod 2] ZMod 2) {vWitness : V} (hWitness : lin vWitness ≠ 0) (target : ZMod 2) :
    2 * (Finset.univ.filter fun u : V => lin u = target).card = Fintype.card V := by
  have hOne : lin vWitness = 1 := (zmod2_cases (lin vWitness)).resolve_left hWitness
  have hFlip :
      (Finset.univ.filter fun u : V => lin u = target).card =
        (Finset.univ.filter fun u : V => lin u ≠ target).card := by
    refine Finset.card_bij (fun u _ => u + vWitness) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [map_add, hu, hOne]; rcases zmod2_cases target with rfl | rfl <;> decide
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨u + vWitness, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, hOne]
        rcases zmod2_cases target with rfl | rfl <;> rcases zmod2_cases (lin u) with hVal | hVal
        · exact absurd hVal hu
        · rw [hVal]; decide
        · rw [hVal]; decide
        · exact absurd hVal hu
      · have h2Smul : vWitness + vWitness = 0 := by
          calc vWitness + vWitness = (1 : ZMod 2) • vWitness + (1 : ZMod 2) • vWitness := by simp
            _ = ((1 : ZMod 2) + 1) • vWitness := (add_smul 1 1 vWitness).symm
            _ = 0 := by simp
        rw [add_assoc, h2Smul, add_zero]
  have hTotal :
      (Finset.univ.filter fun u : V => lin u = target).card +
        (Finset.univ.filter fun u : V => lin u ≠ target).card = Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (p := fun u => lin u = target)
  omega

theorem card_zmod2_shiftedQuad_zero_of_isotropic {r k : ℕ} (hr : 1 ≤ r)
    {subBase : Submodule (ZMod 2) (PairVec (ZMod 2) r)}
    (hDim : Module.finrank (ZMod 2) subBase = r)
    (hZero : ∀ u ∈ subBase, shiftedQuad k u = 0) :
    (Finset.univ.filter fun v : PairVec (ZMod 2) r => shiftedQuad k v = 0).card =
      2 ^ (2 * r - 1) + 2 ^ (r - 1) := by
  classical
  have hIso : ∀ u ∈ subBase, ∀ v ∈ subBase, sympForm u v = 0 := by
    intro u hu v hv
    have hSum := hZero (u + v) (subBase.add_mem hu hv)
    rwa [shiftedQuad_add, hZero u hu, hZero v hv, zero_add, zero_add] at hSum
  have hOrth : sympOrth subBase = subBase := sympOrth_eq_self_of_isotropic hDim hIso
  obtain ⟨subComp, hCompl⟩ := Submodule.exists_isCompl subBase
  let decomp : (subComp × subBase) ≃ₗ[ZMod 2] PairVec (ZMod 2) r :=
    Submodule.prodEquivOfIsCompl subComp subBase hCompl.symm
  have hCompDim : Module.finrank (ZMod 2) subComp = r := by
    have hEquivDim := decomp.finrank_eq
    rw [Module.finrank_prod, finrank_pairVec, hDim] at hEquivDim; omega
  have hCardBase : Fintype.card subBase = 2 ^ r := by
    rw [@Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hDim]
  have hCardComp : Fintype.card subComp = 2 ^ r := by
    rw [@Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hCompDim]
  trans (Finset.univ.filter fun p : subComp × subBase =>
      sympForm p.1.1 p.2.1 = shiftedQuad k p.1.1).card
  · refine Finset.card_bij (fun v _ => decomp.symm v) ?_
      (fun _ _ _ _ hEq => decomp.symm.injective hEq) ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hQuad : shiftedQuad k ((decomp.symm v).1.1 + (decomp.symm v).2.1) = 0 := by
        rw [show (decomp.symm v).1.1 + (decomp.symm v).2.1 = v from decomp.apply_symm_apply v, hv]
      rw [shiftedQuad_add, hZero _ (decomp.symm v).2.2, add_zero] at hQuad
      exact (CharTwo.add_eq_zero.mp hQuad).symm
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨decomp p, ?_, decomp.symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change shiftedQuad k (p.1.1 + p.2.1) = 0
      rw [shiftedQuad_add, hZero p.2.1 p.2.2, add_zero, hp, CharTwo.add_self_eq_zero]
  have hFiberSum :
      (Finset.univ.filter fun p : subComp × subBase =>
          sympForm p.1.1 p.2.1 = shiftedQuad k p.1.1).card =
        ∑ w : subComp,
          (Finset.univ.filter fun u : subBase => sympForm w.1 u.1 = shiftedQuad k w.1).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
  rw [hFiberSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : subComp))]
  have hZeroTerm :
      (Finset.univ.filter fun u : subBase =>
          sympForm ((0 : subComp).1) u.1 = shiftedQuad k (0 : subComp).1).card = 2 ^ r := by
    have hAll : (Finset.univ.filter fun u : subBase =>
        sympForm ((0 : subComp).1) u.1 = shiftedQuad k (0 : subComp).1) = Finset.univ := by
      ext u; simp [sympForm]
    rw [hAll, Finset.card_univ, hCardBase]
  have hNonzeroTerm : ∀ w ∈ (Finset.univ : Finset subComp).erase 0,
      (Finset.univ.filter fun u : subBase => sympForm w.1 u.1 = shiftedQuad k w.1).card =
        2 ^ (r - 1) := by
    intro w hw
    have hwNotOrth : w.1 ∉ sympOrth subBase := by
      rw [hOrth]
      intro hMem
      have hInf : w.1 ∈ subBase ⊓ subComp := ⟨hMem, w.2⟩
      rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hInf
      exact (Finset.mem_erase.mp hw).1 (Subtype.ext hInf)
    rw [mem_sympOrth] at hwNotOrth
    push Not at hwNotOrth
    obtain ⟨uWitness, huMem, hPairNe⟩ := hwNotOrth
    have hTwice := card_zmod2_linear_fiber (sympRestrict subBase w.1)
      (vWitness := ⟨uWitness, huMem⟩) hPairNe (shiftedQuad k w.1)
    change 2 * (Finset.univ.filter fun u : subBase => sympForm w.1 u.1 = shiftedQuad k w.1).card =
      Fintype.card subBase at hTwice
    have hPow := two_mul_pow_pred hr
    rw [hCardBase] at hTwice; omega
  rw [hZeroTerm, Finset.sum_congr rfl hNonzeroTerm, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : subComp)), Finset.card_univ, hCardComp,
    smul_eq_mul]
  have hPowOne : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have hPowHalf := two_mul_pow_pred hr
  have hPowProd : 2 ^ r * 2 ^ (r - 1) = 2 ^ (2 * r - 1) := by
    rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hExpand : (2 ^ r - 1) * 2 ^ (r - 1) + 2 ^ (r - 1) = 2 ^ r * 2 ^ (r - 1) := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
  omega

/-- Over every field `F` of characteristic `2` and every `r ≥ 1`, `variety (shiftedQuad 1)`
contains no `r`-dimensional `F`-linear subspace. -/
theorem not_exists_isotropic_subspace_ellipticQuad {F : Type*} [Field F] [CharP F 2] {r : ℕ}
    (hr : 1 ≤ r) :
    ¬ ∃ L : Submodule F (PairVec F r),
      Module.finrank F L = r ∧ ∀ u ∈ L, u ∈ variety (shiftedQuad 1) := by
  rintro ⟨L, hDim, hSub⟩
  obtain ⟨subBase, hBaseDim, hBaseZero⟩ := exists_zmod2_isotropic_subspace hDim hSub
  have hEq : 2 ^ (2 * r - 1) - 2 ^ (r - 1) = 2 ^ (2 * r - 1) + 2 ^ (r - 1) :=
    (card_zmod2_ellipticQuad_zero r hr).symm.trans
      (card_zmod2_shiftedQuad_zero_of_isotropic hr hBaseDim hBaseZero)
  have hPos : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by omega)
  have hLe : 2 ^ (r - 1) ≤ 2 ^ (2 * r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-! ## Hyperbolic witness subspace and linear non-equivalence -/

/-- The coordinate `r`-plane `{v | ∀ i, v (Sum.inl i) = 0}` inside `variety (shiftedQuad 0)`. -/
def hyperbolicSubspace (F : Type*) [Field F] (r : ℕ) : Submodule F (PairVec F r) where
  carrier := {v | ∀ i : Fin r, v (Sum.inl i) = 0}
  add_mem' hu hv i := by simp [hu i, hv i]
  zero_mem' _ := rfl
  smul_mem' _ _ hv i := by simp [hv i]

theorem finrank_hyperbolicSubspace (F : Type*) [Field F] (r : ℕ) :
    Module.finrank F (hyperbolicSubspace F r) = r := by
  let embEquiv : (Fin r → F) ≃ₗ[F] hyperbolicSubspace F r :=
    { toFun := fun y =>
        ⟨fun idx => match idx with | Sum.inl _ => 0 | Sum.inr i => y i, fun _ => rfl⟩
      map_add' := fun _ _ => Subtype.ext (funext fun idx => by cases idx <;> simp)
      map_smul' := fun _ _ => Subtype.ext (funext fun idx => by cases idx <;> simp)
      invFun := fun v i => v.1 (Sum.inr i)
      left_inv := fun _ => rfl
      right_inv := fun v => Subtype.ext (funext fun idx => by cases idx with
        | inl i => exact (v.2 i).symm
        | inr _ => rfl) }
  rw [← embEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem hyperbolicSubspace_subset_variety {F : Type*} [Field F] {r : ℕ} :
    ∀ v ∈ hyperbolicSubspace F r, v ∈ variety (shiftedQuad 0) := fun v hv =>
  ⟨by simp only [shiftedQuad_zero, hyperbolicQuad]; exact Finset.sum_eq_zero fun i _ => by simp [hv i],
   by simp only [cubicForm]; exact Finset.sum_eq_zero fun i _ => by simp [hv i]⟩

/-- Over every field `F` of characteristic `2` and every `r ≥ 1`, no linear automorphism of
`PairVec F r` maps `variety (shiftedQuad 0)` onto `variety (shiftedQuad 1)`. -/
theorem no_linearEquiv_hyperbolic_elliptic {F : Type*} [Field F] [CharP F 2] {r : ℕ}
    (hr : 1 ≤ r) :
    ¬ ∃ φ : PairVec F r ≃ₗ[F] PairVec F r,
      φ '' variety (shiftedQuad 0) = variety (shiftedQuad 1) := by
  rintro ⟨φ, hImg⟩
  apply not_exists_isotropic_subspace_ellipticQuad (F := F) hr
  refine ⟨Submodule.map φ.toLinearMap (hyperbolicSubspace F r),
    by rw [LinearEquiv.finrank_map_eq, finrank_hyperbolicSubspace], ?_⟩
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
  rw [← hImg]
  exact ⟨v, hyperbolicSubspace_subset_variety v hv, rfl⟩

end TruthMines.Results.ModularIsomorphismVarieties
