module

public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# The projective modular group and Manin relations

We prove the classical free product presentation by the real projective
action, then use it to integrate unimodular-edge values to a unique
normalized potential on Mathlib's cusp point type.
-/

@[expose] public section

open Matrix Matrix.SpecialLinearGroup ModularGroup OnePoint
open scoped MatrixGroups

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

local notation "G" => SL(2, ℤ)
local notation "P" => PSL(2, ℤ)

/-- The canonical map from the integral modular group to its projective quotient. -/
abbrev projectiveModularQuotient : G →* P := QuotientGroup.mk' (Subgroup.center G)

private theorem neg_one_center : (-1 : G) ∈ Subgroup.center G := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨-1, by norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem psl_S_sq : (projectiveModularQuotient S)^2 = 1 := by
  have h : (S : G)^2 = -1 := by
    apply Subtype.ext
    rw [pow_two, Matrix.SpecialLinearGroup.coe_mul, S_mul_S_eq]
    rfl
  rw [← map_pow, h]
  exact (QuotientGroup.eq_one_iff _).mpr neg_one_center

private theorem psl_ST_cube : (projectiveModularQuotient (S * T))^3 = 1 := by
  have he : (S * T : G)^3 = -1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_succ, Matrix.SpecialLinearGroup.coe_mul, coe_S, coe_T, Matrix.mul_fin_two]
  rw [← map_pow, he]
  exact (QuotientGroup.eq_one_iff _).mpr neg_one_center

private theorem center_eq_one_or_neg (z : G) (hz : z ∈ Subgroup.center G) :
    z = 1 ∨ z = -1 := by
  obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
  have hr' : r * r = 1 := by simpa [pow_two] using hr
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hr' with h | h
  · left
    rw [h.1] at he
    apply Subtype.ext
    simpa using he.symm
  · right
    rw [h.1] at he
    apply Subtype.ext
    ext i j
    have he' := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ => m i j) he
    fin_cases i <;> fin_cases j <;> simpa [Matrix.scalar_apply] using he'.symm

private theorem neg_one_mapGL : mapGL ℝ (-1 : G) = -1 := by
  simp only [Units.ext_iff, mapGL_coe_matrix, map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem neg_one_smul_boundary (x : OnePoint ℝ) :
    (-1 : GL (Fin 2) ℝ) • x = x := by
  cases x with
  | infty => rw [smul_infty_eq_self_iff]; simp
  | coe x => simp [smul_some_eq_ite]

/-- The projective modular group's action on Mathlib's real projective line. -/
@[no_expose] noncomputable def pslBoundaryPerm : P →* Equiv.Perm (OnePoint ℝ) :=
  QuotientGroup.lift (Subgroup.center G)
    ((MulAction.toPermHom (GL (Fin 2) ℝ) (OnePoint ℝ)).comp (mapGL ℝ)) fun z hz => by
      rcases center_eq_one_or_neg z hz with rfl | rfl
      · simp
      · ext x
        change (mapGL ℝ (-1 : G)) • x = x
        rw [neg_one_mapGL, neg_one_smul_boundary]

noncomputable section

local instance : MulAction P (OnePoint ℝ) :=
  MulAction.compHom (OnePoint ℝ) pslBoundaryPerm

private theorem psl_smul (z : G) (x : OnePoint ℝ) :
    projectiveModularQuotient z • x = mapGL ℝ z • x := rfl

private def intPowers {A : Type*} [Group A] (g : A) : ℤ →+ Additive A where
  toFun i := Additive.ofMul (g ^ i)
  map_zero' := zpow_zero g
  map_add' _ _ := zpow_add g _ _

private def finitePowers {A : Type*} [Group A] (n : ℕ) (g : A) (h : g ^ n = 1) :
    Multiplicative (ZMod n) →* A :=
  (ZMod.lift n ⟨intPowers g, by
    change g ^ (n : ℤ) = (1 : A)
    simpa only [zpow_natCast] using h⟩).toMultiplicativeLeft

private theorem finitePowers_arg {A : Type*} [Group A] (n : ℕ) (g : A) (h : g ^ n = 1) (j : ℤ) :
    finitePowers n g h (Multiplicative.ofAdd (j : ZMod n)) = g ^ j := by
  change Additive.toMul (ZMod.lift n _ (j : ZMod n)) = _
  rw [ZMod.lift_coe]
  rfl

/-- The two cyclic degrees in the modular group presentation. -/
abbrev modularFactorOrder : Bool → ℕ
  | false => 2
  | true => 3

/-- The cyclic factors of modularFactorOrder two and three. -/
abbrev ModularFactors (i : Bool) := Multiplicative (ZMod (modularFactorOrder i))

private def factorMap : ∀ i, ModularFactors i →* P
  | false => finitePowers 2 (projectiveModularQuotient S) psl_S_sq
  | true => finitePowers 3 (projectiveModularQuotient (S * T)) psl_ST_cube

private def pingPongSet (i : Bool) : Set (OnePoint ℝ) :=
  { p | ∃ x : ℝ, (if i then x < 0 else 0 < x) ∧ p = (x : OnePoint ℝ) }

private theorem s_smul_of_neg (x : ℝ) (hx : x < 0) :
    projectiveModularQuotient S • (x : OnePoint ℝ) = ((-1 / x : ℝ) : OnePoint ℝ) := by
  rw [psl_smul, smul_some_eq_ite]
  simp [coe_S, hx.ne]

private theorem st_matrix : ((S * T : G) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.SpecialLinearGroup.coe_mul, coe_S, coe_T, Matrix.mul_fin_two]

private theorem st_sq_matrix :
    (!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ)^2 = !![-1, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_fin_two]

private theorem st_smul_of_pos (x : ℝ) (hx : 0 < x) :
    projectiveModularQuotient (S * T : G) • (x : OnePoint ℝ) = ((-1 / (x + 1) : ℝ) : OnePoint ℝ) := by
  have hn : x + 1 ≠ 0 := by linarith
  rw [psl_smul, smul_some_eq_ite]
  simp only [mapGL_coe_matrix, st_matrix, map_apply_coe]
  norm_num [hn]

private theorem st_sq_smul_of_pos (x : ℝ) (hx : 0 < x) :
    (projectiveModularQuotient (S * T : G))^2 • (x : OnePoint ℝ) = (((-x - 1) / x : ℝ) : OnePoint ℝ) := by
  rw [← map_pow, psl_smul, smul_some_eq_ite]
  simp only [mapGL_coe_matrix, Matrix.SpecialLinearGroup.coe_pow, st_matrix, st_sq_matrix, map_apply_coe]
  norm_num [hx.ne', sub_eq_add_neg]

private theorem nonzero_zmod_two (z : ZMod 2) (hz : z ≠ 0) : z = 1 := by
  have h := ZMod.val_lt z
  have hz' : z.val ≠ 0 := by simpa using hz
  have he : z.val = 1 := by omega
  simpa [he] using (ZMod.natCast_zmod_val z).symm

private theorem nonzero_zmod_three (z : ZMod 3) (hz : z ≠ 0) : z = 1 ∨ z = 2 := by
  have h := ZMod.val_lt z
  have hz' : z.val ≠ 0 := by simpa using hz
  rcases (show z.val = 1 ∨ z.val = 2 by omega) with he | he
  · left
    simpa [he] using (ZMod.natCast_zmod_val z).symm
  · right
    simpa [he] using (ZMod.natCast_zmod_val z).symm

private theorem pingPongNonempty (b : Bool) : (pingPongSet b).Nonempty := by
  cases b
  · exact ⟨((1 : ℝ) : OnePoint ℝ), 1, by norm_num, rfl⟩
  · exact ⟨((-1 : ℝ) : OnePoint ℝ), -1, by norm_num, rfl⟩

private theorem pingPongDisjoint : Pairwise (fun i j => Disjoint (pingPongSet i) (pingPongSet j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have he : x = y := OnePoint.coe_injective hxy
  subst y
  cases i <;> cases j <;> simp_all <;> linarith

open scoped Pointwise

private theorem pingPongAction : Pairwise
    (fun i j => ∀ g : ModularFactors i, g ≠ 1 → factorMap i g • pingPongSet j ⊆ pingPongSet i) := by
  intro i j hij g hg
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  cases i <;> cases j
  · exact (hij rfl).elim
  · change x < 0 at hx
    have he : g = Multiplicative.ofAdd (1 : ZMod 2) :=
      nonzero_zmod_two g.toAdd hg
    have hmap : factorMap false g = projectiveModularQuotient S := by
      rw [he]
      simpa [factorMap] using finitePowers_arg 2 (projectiveModularQuotient S) psl_S_sq 1
    exact ⟨-1 / x, div_pos_of_neg_of_neg (by norm_num) hx, hmap ▸ s_smul_of_neg x hx⟩
  · change 0 < x at hx
    rcases nonzero_zmod_three g.toAdd hg with h1 | h2
    · have he : g = Multiplicative.ofAdd (1 : ZMod 3) := h1
      have hmap : factorMap true g = projectiveModularQuotient (S * T) := by
        rw [he]
        simpa [factorMap] using finitePowers_arg 3 (projectiveModularQuotient (S * T)) psl_ST_cube 1
      exact ⟨-1 / (x + 1), div_neg_of_neg_of_pos (by norm_num) (by linarith),
        hmap ▸ st_smul_of_pos x hx⟩
    · have he : g = Multiplicative.ofAdd (2 : ZMod 3) := h2
      have hmap : factorMap true g = (projectiveModularQuotient (S * T))^2 := by
        rw [he]
        simpa [factorMap] using finitePowers_arg 3 (projectiveModularQuotient (S * T)) psl_ST_cube 2
      exact ⟨(-x - 1) / x, div_neg_of_neg_of_pos (by linarith) hx, hmap ▸ st_sq_smul_of_pos x hx⟩
  · exact (hij rfl).elim

open Monoid.CoprodI

private def modularLift : Monoid.CoprodI ModularFactors →* P := lift factorMap

private theorem modularLift_injective : Function.Injective modularLift := by
  apply lift_injective_of_ping_pong factorMap _ pingPongSet pingPongNonempty pingPongDisjoint
    pingPongAction
  right
  refine ⟨true, ?_⟩
  change 3 ≤ Cardinal.mk (Multiplicative (ZMod 3))
  rw [Cardinal.mk_fintype]
  change 3 ≤ (Fintype.card (ZMod 3) : Cardinal)
  rw [ZMod.card]
  norm_num

private theorem modularLift_surjective : Function.Surjective modularLift := by
  let H := modularLift.range
  have hs : projectiveModularQuotient S ∈ H := by
    refine ⟨of (i := false) (Multiplicative.ofAdd (1 : ZMod 2)), ?_⟩
    simpa [modularLift, factorMap] using finitePowers_arg 2 (projectiveModularQuotient S) psl_S_sq 1
  have hst : projectiveModularQuotient (S * T) ∈ H := by
    refine ⟨of (i := true) (Multiplicative.ofAdd (1 : ZMod 3)), ?_⟩
    simpa [modularLift, factorMap] using finitePowers_arg 3 (projectiveModularQuotient (S * T)) psl_ST_cube 1
  have ht : projectiveModularQuotient T ∈ H := by
    have h := H.mul_mem (H.inv_mem hs) hst
    simpa [map_mul, mul_assoc] using h
  have hgen : Subgroup.closure ({S,T} : Set G) ≤ H.comap projectiveModularQuotient := by
    apply (Subgroup.closure_le (H.comap projectiveModularQuotient)).2
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact hs
    · exact ht
  intro g
  obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) g
  exact hgen (by simp [SpecialLinearGroup.SL2Z_generators])

/-- The classical free product presentation of Mathlib's projective modular group. -/
@[no_expose] def modularFreeProductEquiv : Monoid.CoprodI ModularFactors ≃* P :=
  MulEquiv.ofBijective modularLift ⟨modularLift_injective, modularLift_surjective⟩


variable {V : Type*} [AddCommGroup V]

/-- The projective inversion generator. -/
abbrev projectiveModularS : P := projectiveModularQuotient S
/-- The order-three projective generator given by ST. -/
abbrev projectiveModularR : P := projectiveModularQuotient (S * T)
private abbrev tBar : P := projectiveModularQuotient T

/-- The two oriented-edge relations on Manin generators. -/
def ManinConditions (e : P → V) : Prop :=
  (∀ g, e g + e (g * projectiveModularS) = 0) ∧
    (∀ g, e g + e (g * projectiveModularR) + e (g * projectiveModularR^2) = 0)

private def maninStep (e : P → V) (u : P) : Equiv.Perm (V × P) where
  toFun x := (x.1 + e x.2, x.2 * u)
  invFun x := (x.1 - e (x.2 * u⁻¹), x.2 * u⁻¹)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]

private theorem maninStep_s_sq (e : P → V) (h : ManinConditions e) :
    maninStep e projectiveModularS ^ 2 = 1 := by
  apply Equiv.ext
  intro x
  change (x.1 + e x.2 + e (x.2 * projectiveModularS), x.2 * projectiveModularS * projectiveModularS) = x
  rw [add_assoc, h.1, add_zero, mul_assoc, ← pow_two, psl_S_sq, mul_one]

private theorem maninStep_r_cube (e : P → V) (h : ManinConditions e) :
    maninStep e projectiveModularR ^ 3 = 1 := by
  apply Equiv.ext
  intro x
  apply Prod.ext
  · change x.1 + e x.2 + e (x.2 * projectiveModularR) + e (x.2 * projectiveModularR * projectiveModularR) = x.1
    rw [mul_assoc x.2 projectiveModularR projectiveModularR, ← pow_two]
    calc
      _ = x.1 + (e x.2 + e (x.2 * projectiveModularR) + e (x.2 * projectiveModularR^2)) := by abel
      _ = _ := by rw [h.2, add_zero]
  · change x.2 * projectiveModularR * projectiveModularR * projectiveModularR = x.2
    calc
      _ = x.2 * projectiveModularR^3 := by simp [pow_succ, mul_assoc]
      _ = _ := by rw [psl_ST_cube, mul_one]

private def maninFactorMap (e : P → V) (h : ManinConditions e) :
    ∀ i, ModularFactors i →* Equiv.Perm (V × P)
  | false => finitePowers 2 (maninStep e projectiveModularS)⁻¹ (by rw [inv_pow, maninStep_s_sq e h, inv_one])
  | true => finitePowers 3 (maninStep e projectiveModularR)⁻¹ (by rw [inv_pow, maninStep_r_cube e h, inv_one])

private def maninStateHom (e : P → V) (h : ManinConditions e) : P →* Equiv.Perm (V × P) :=
  (lift (maninFactorMap e h)).comp modularFreeProductEquiv.symm.toMonoidHom

private def maninState (e : P → V) (h : ManinConditions e) (g : P) :
    Equiv.Perm (V × P) := (maninStateHom e h g)⁻¹

private theorem maninState_mul (e : P → V) (h : ManinConditions e) (g g' : P) :
    maninState e h (g * g') = maninState e h g' * maninState e h g := by
  simp [maninState, _root_.mul_inv_rev]

private theorem maninState_one (e : P → V) (h : ManinConditions e) :
    maninState e h 1 = 1 := by simp [maninState]

private theorem maninState_s (e : P → V) (h : ManinConditions e) :
    maninState e h projectiveModularS = maninStep e projectiveModularS := by
  let x : ModularFactors false := Multiplicative.ofAdd (1 : ZMod 2)
  have he : modularFreeProductEquiv (of x) = projectiveModularS := by
    change lift factorMap (of x) = _
    simpa [x, factorMap] using finitePowers_arg 2 projectiveModularS psl_S_sq 1
  have hi := modularFreeProductEquiv.symm_apply_eq.mpr he.symm
  simp only [maninState, maninStateHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hi,
    lift_of]
  simpa [x, maninFactorMap] using congrArg Inv.inv
    (finitePowers_arg 2 ((maninStep e projectiveModularS)⁻¹)
      (by rw [inv_pow, maninStep_s_sq e h, inv_one]) 1)

private theorem maninState_r (e : P → V) (h : ManinConditions e) :
    maninState e h projectiveModularR = maninStep e projectiveModularR := by
  let x : ModularFactors true := Multiplicative.ofAdd (1 : ZMod 3)
  have he : modularFreeProductEquiv (of x) = projectiveModularR := by
    change lift factorMap (of x) = _
    simpa [x, factorMap] using finitePowers_arg 3 projectiveModularR psl_ST_cube 1
  have hi := modularFreeProductEquiv.symm_apply_eq.mpr he.symm
  simp only [maninState, maninStateHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hi,
    lift_of]
  simpa [x, maninFactorMap] using congrArg Inv.inv
    (finitePowers_arg 3 ((maninStep e projectiveModularR)⁻¹)
      (by rw [inv_pow, maninStep_r_cube e h, inv_one]) 1)

private theorem maninState_t_fst (e : P → V) (h : ManinConditions e) (x : V × P) :
    (maninState e h tBar x).1 = x.1 := by
  have ht : projectiveModularS * projectiveModularR = tBar := by
    change projectiveModularQuotient S * projectiveModularQuotient (S * T) = projectiveModularQuotient T
    rw [map_mul, ← mul_assoc, ← pow_two, psl_S_sq, one_mul]
  rw [← ht, maninState_mul, maninState_s, maninState_r]
  change x.1 + e x.2 + e (x.2 * projectiveModularS) = x.1
  rw [add_assoc, h.1, add_zero]


private theorem psl_eq_top_of_s_r (H : Subgroup P) (hs : projectiveModularS ∈ H) (hr : projectiveModularR ∈ H) : H = ⊤ := by
  have ht : tBar ∈ H := by
    have he := H.mul_mem (H.inv_mem hs) hr
    simpa [projectiveModularS, projectiveModularR, tBar, map_mul, mul_assoc] using he
  have hgen : Subgroup.closure ({S,T} : Set G) ≤ H.comap projectiveModularQuotient := by
    apply (Subgroup.closure_le (H.comap projectiveModularQuotient)).2
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact hs
    · exact ht
  apply top_unique
  intro g _
  obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) g
  exact hgen (by simp [SpecialLinearGroup.SL2Z_generators])

private theorem maninState_snd (e : P → V) (h : ManinConditions e) (g : P) (x : V × P) :
    (maninState e h g x).2 = x.2 * g := by
  let B : Subgroup P := {
    carrier := {a | ∀ y : V × P, (maninState e h a y).2 = y.2 * a}
    one_mem' := by simp [maninState_one]
    mul_mem' := by
      intro a b ha hb y
      rw [maninState_mul, Equiv.Perm.mul_apply, hb, ha, mul_assoc]
    inv_mem' := by
      intro a ha y
      have he := ha (maninState e h a⁻¹ y)
      rw [← Equiv.Perm.mul_apply, ← maninState_mul, inv_mul_cancel, maninState_one,
        Equiv.Perm.one_apply] at he
      calc
        _ = (maninState e h a⁻¹ y).2 * a * a⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [← he] }
  have bs : projectiveModularS ∈ B := fun y => by rw [maninState_s]; rfl
  have br : projectiveModularR ∈ B := fun y => by rw [maninState_r]; rfl
  have hb : g ∈ B := by rw [psl_eq_top_of_s_r B bs br]; exact Subgroup.mem_top _
  exact hb x

private def fixesFst (V : Type*) : Subgroup (Equiv.Perm (V × P)) where
  carrier := {u | ∀ x : V × P, (u x).1 = x.1}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb x
    exact (ha (b x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    have he := ha (a⁻¹ x)
    simpa using he.symm

private theorem maninState_t_zpow_fst (e : P → V) (h : ManinConditions e)
    (n : ℤ) (x : V × P) : (maninState e h (tBar ^ n) x).1 = x.1 := by
  have ht : maninState e h tBar ∈ fixesFst V := maninState_t_fst e h
  have hpow : maninState e h (tBar ^ n) = (maninState e h tBar)^n := by
    simp [maninState]
  rw [hpow]
  exact ((fixesFst V).zpow_mem ht n) x

private theorem psl_neg (m : G) : projectiveModularQuotient (-m) = projectiveModularQuotient m := by
  have hn : projectiveModularQuotient (-1) = 1 := (QuotientGroup.eq_one_iff _).mpr neg_one_center
  rw [← neg_one_mul, map_mul, hn, one_mul]

private theorem pslFixInfty (g : P) (h : g • (∞ : OnePoint ℝ) = ∞) :
    ∃ n : ℤ, g = tBar^n := by
  obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) g
  rw [psl_smul, OnePoint.smul_infty_eq_self_iff] at h
  have h0 : m 1 0 = 0 := by simpa using h
  have hd : m 0 0 * m 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, h0, mul_zero, sub_zero] using det_coe m
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hd with ⟨h00, h11⟩ | ⟨h00, h11⟩
  · refine ⟨m 0 1, ?_⟩
    have hm : m = T ^ (m 0 1 : ℤ) := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coe_T_zpow, h00, h11, h0]
    exact (congrArg projectiveModularQuotient hm).trans (map_zpow projectiveModularQuotient T _)
  · refine ⟨-(m 0 1), ?_⟩
    have hm : m = -(T ^ (-(m 0 1) : ℤ)) := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coe_T_zpow, h00, h11, h0]
    exact (congrArg projectiveModularQuotient hm).trans (by rw [psl_neg, map_zpow])

/-- The actual parabolic fixed points of the modular group, as defined in Mathlib. -/
abbrev ManinCusps := {x : OnePoint ℝ // IsCusp x 𝒮ℒ}

/-- The cusp obtained by sending infinity through a projective matrix. -/
@[no_expose] def maninCuspAt (g : P) : ManinCusps :=
  ⟨g • ∞, by
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) g
    exact isCusp_SL2Z_iff'.mpr ⟨m, psl_smul m ∞⟩⟩

/-- Compute the modular cusp using an integral matrix representative. -/
theorem maninCuspAt_integral_val (g : G) :
    (maninCuspAt (projectiveModularQuotient g)).val = mapGL ℝ g • (∞ : OnePoint ℝ) :=
  psl_smul g ∞

theorem maninCuspAt_surjective : Function.Surjective maninCuspAt := by
  rintro ⟨x,hx⟩
  obtain ⟨m,hm⟩ := isCusp_SL2Z_iff'.mp hx
  exact ⟨projectiveModularQuotient m, Subtype.ext ((psl_smul m ∞).trans hm.symm)⟩

private theorem cuspAt_eq_transport (g h : P) (he : maninCuspAt h = maninCuspAt g) :
    ∃ n : ℤ, h = g * tBar^n := by
  have he' : h • (∞ : OnePoint ℝ) = g • ∞ := congrArg Subtype.val he
  have hf : (g⁻¹ * h) • (∞ : OnePoint ℝ) = ∞ := by rw [mul_smul, he', inv_smul_smul]
  obtain ⟨n, hn⟩ := pslFixInfty (g⁻¹*h) hf
  exact ⟨n, by rw [← hn]; simp⟩

private def cuspPotential (e : P → V) (h : ManinConditions e) (x : ManinCusps) : V :=
  (maninState e h ((maninCuspAt_surjective x).choose) (0,1)).1

private theorem cuspPotential_cuspAt (e : P → V) (h : ManinConditions e) (g : P) :
    cuspPotential e h (maninCuspAt g) = (maninState e h g (0,1)).1 := by
  obtain ⟨n, hn⟩ := cuspAt_eq_transport g ((maninCuspAt_surjective _).choose)
    (maninCuspAt_surjective (maninCuspAt g)).choose_spec
  rw [cuspPotential, hn, maninState_mul, Equiv.Perm.mul_apply, maninState_t_zpow_fst]

private theorem cuspPotential_base (e : P → V) (h : ManinConditions e) :
    cuspPotential e h (maninCuspAt 1) = 0 := by
  rw [cuspPotential_cuspAt, maninState_one]
  rfl

private theorem cuspPotential_edge (e : P → V) (h : ManinConditions e) (g : P) :
    cuspPotential e h (maninCuspAt (g * projectiveModularS)) - cuspPotential e h (maninCuspAt g) = e g := by
  rw [cuspPotential_cuspAt, cuspPotential_cuspAt, maninState_mul, Equiv.Perm.mul_apply,
    maninState_s]
  change (maninState e h g (0,1)).1 + e (maninState e h g (0,1)).2
    - (maninState e h g (0,1)).1 = e g
  rw [maninState_snd, one_mul, add_sub_cancel_left]


private theorem cuspAt_mul_t (g : P) : maninCuspAt (g * tBar) = maninCuspAt g := by
  apply Subtype.ext
  change (g * tBar) • (∞ : OnePoint ℝ) = g • ∞
  rw [mul_smul, psl_smul]
  congr 1
  rw [smul_infty_eq_self_iff]
  simp [coe_T]

private theorem cuspAt_mul_r (g : P) : maninCuspAt (g * projectiveModularR) = maninCuspAt (g * projectiveModularS) := by
  have hr : projectiveModularR = projectiveModularS * tBar := map_mul projectiveModularQuotient S T
  rw [hr, ← mul_assoc, cuspAt_mul_t]

theorem maninEdgeDiff_conditions (f : ManinCusps → V) :
    ManinConditions (fun g => f (maninCuspAt (g * projectiveModularS)) - f (maninCuspAt g)) := by
  let e := fun g => f (maninCuspAt (g * projectiveModularS)) - f (maninCuspAt g)
  change ManinConditions e
  constructor
  · intro g
    have hs : g * projectiveModularS * projectiveModularS = g := by rw [mul_assoc, ← pow_two, psl_S_sq, mul_one]
    change (f (maninCuspAt (g * projectiveModularS)) - f (maninCuspAt g)) +
      (f (maninCuspAt (g * projectiveModularS * projectiveModularS)) - f (maninCuspAt (g * projectiveModularS))) = 0
    rw [hs]
    abel
  · intro g
    have hr (k : P) : e k = f (maninCuspAt (k * projectiveModularR)) - f (maninCuspAt k) := by
      rw [cuspAt_mul_r]
    calc
      e g + e (g * projectiveModularR) + e (g * projectiveModularR^2) =
          f (maninCuspAt (g * projectiveModularR^2 * projectiveModularR)) - f (maninCuspAt g) := by
        rw [hr g, hr (g * projectiveModularR), hr (g * projectiveModularR^2), mul_assoc g projectiveModularR projectiveModularR, ← pow_two]
        abel
      _ = 0 := by rw [mul_assoc, ← pow_succ, psl_ST_cube, mul_one, sub_self]

theorem maninPotential_unique (f f' : ManinCusps → V)
    (hb : f (maninCuspAt 1) = f' (maninCuspAt 1))
    (hd : ∀ g, f (maninCuspAt (g * projectiveModularS)) - f (maninCuspAt g) =
      f' (maninCuspAt (g * projectiveModularS)) - f' (maninCuspAt g)) : f = f' := by
  let d := fun c => f c - f' c
  have he (g : P) : d (maninCuspAt (g * projectiveModularS)) = d (maninCuspAt g) := by
    calc
      _ = (f (maninCuspAt (g * projectiveModularS)) - f (maninCuspAt g)) -
          (f' (maninCuspAt (g * projectiveModularS)) - f' (maninCuspAt g)) + d (maninCuspAt g) := by dsimp [d]; abel
      _ = _ := by rw [hd, sub_self, zero_add]
  let H : Subgroup P := {
    carrier := {a | ∀ g : P, d (maninCuspAt (g * a)) = d (maninCuspAt g)}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb g
      rw [← mul_assoc]
      exact (hb (g*a)).trans (ha g)
    inv_mem' := by
      intro a ha g
      have h := ha (g*a⁻¹)
      simpa [mul_assoc] using h.symm }
  have hs : projectiveModularS ∈ H := he
  have hr : projectiveModularR ∈ H := fun g => by rw [cuspAt_mul_r]; exact he g
  funext x
  obtain ⟨g, rfl⟩ := maninCuspAt_surjective x
  have hm : g ∈ H := by rw [psl_eq_top_of_s_r H hs hr]; exact Subgroup.mem_top _
  have h := hm 1
  change d (maninCuspAt (1*g)) = d (maninCuspAt 1) at h
  rw [one_mul] at h
  exact sub_eq_zero.mp (h.trans (sub_eq_zero.mpr hb))

/-- The order-two and order-three Manin relations are exactly the relations on
oriented unimodular cusp edges: any such values are the differences of a
unique potential normalized at infinity. -/
theorem maninRelations_iff (e : P → V) :
    ManinConditions e ↔ ∃! f : ManinCusps → V,
      f (maninCuspAt 1) = 0 ∧ ∀ g, f (maninCuspAt (g * projectiveModularS)) - f (maninCuspAt g) = e g := by
  constructor
  · intro h
    refine ⟨cuspPotential e h, ⟨cuspPotential_base e h, cuspPotential_edge e h⟩, ?_⟩
    intro f hf
    exact maninPotential_unique f (cuspPotential e h) (hf.1.trans (cuspPotential_base e h).symm)
      fun g => (hf.2 g).trans (cuspPotential_edge e h g).symm
  · rintro ⟨f, hf, _⟩
    have he : e = fun g => f (maninCuspAt (g * projectiveModularS)) - f (maninCuspAt g) := funext fun g => (hf.2 g).symm
    rw [he]
    exact maninEdgeDiff_conditions f


/-- Translate a cusp using the real projective action. -/
@[no_expose] def maninCuspTranslate (a : P) (x : ManinCusps) : ManinCusps :=
  ⟨a • x.val, by
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) a
    rw [psl_smul]
    exact x.property.smul_of_mem ⟨m, rfl⟩⟩

theorem maninCuspTranslate_at (a g : P) :
    maninCuspTranslate a (maninCuspAt g) = maninCuspAt (a*g) := by
  apply Subtype.ext
  exact (mul_smul a g (∞ : OnePoint ℝ)).symm

/-- For any subgroup of the projective modular group, left invariance and the
two Manin relations are the complete relations on unimodular cusp edges.
The normalized potential is equivariant up to an additive constant. -/
theorem maninRelations_subgroup_iff (Γ : Subgroup P) (e : P → V) :
    (ManinConditions e ∧ ∀ a : Γ, ∀ g, e (a.val*g) = e g) ↔
      ∃! f : ManinCusps → V, f (maninCuspAt 1) = 0 ∧
        (∀ g, f (maninCuspAt (g*projectiveModularS)) - f (maninCuspAt g) = e g) ∧
        (∀ a : Γ, ∀ g, f (maninCuspAt (a.val*g)) - f (maninCuspAt a.val) = f (maninCuspAt g)) := by
  constructor
  · rintro ⟨he, hInv⟩
    obtain ⟨f, hf, huniq⟩ := (maninRelations_iff e).1 he
    refine ⟨f, ⟨hf.1, hf.2, ?_⟩, fun g hg => huniq g ⟨hg.1, hg.2.1⟩⟩
    intro a g
    let fa := fun x => f (maninCuspTranslate a.val x) - f (maninCuspAt a.val)
    have hbase : fa (maninCuspAt 1) = 0 := by simp [fa, maninCuspTranslate_at]
    have hedge (k : P) : fa (maninCuspAt (k*projectiveModularS)) - fa (maninCuspAt k) = e k := by
      calc
        _ = f (maninCuspAt (a.val * (k*projectiveModularS))) - f (maninCuspAt (a.val * k)) := by
          simp only [fa, maninCuspTranslate_at]
          abel
        _ = e (a.val*k) := by rw [← mul_assoc, hf.2]
        _ = e k := hInv a k
    simpa only [fa, maninCuspTranslate_at] using congrFun (huniq fa ⟨hbase, hedge⟩) (maninCuspAt g)
  · rintro ⟨f, hf, _⟩
    refine ⟨(maninRelations_iff e).2 ⟨f, ⟨hf.1, hf.2.1⟩,
      fun g hg => maninPotential_unique g f (hg.1.trans hf.1.symm)
        fun k => (hg.2 k).trans (hf.2.1 k).symm⟩, ?_⟩
    intro a g
    have h1 := hf.2.2 a (g*projectiveModularS)
    have h2 := hf.2.2 a g
    rw [← mul_assoc] at h1
    calc
      e (a.val*g) = f (maninCuspAt (a.val*g*projectiveModularS)) - f (maninCuspAt (a.val*g)) :=
        (hf.2.1 (a.val*g)).symm
      _ = (f (maninCuspAt (a.val*g*projectiveModularS)) - f (maninCuspAt a.val)) -
          (f (maninCuspAt (a.val*g)) - f (maninCuspAt a.val)) := by abel
      _ = _ := by rw [h1, h2, hf.2.1]


/-- The projective action of an integral matrix agrees with its real matrix action. -/
theorem maninCuspTranslate_integral_val (g : G) (x : ManinCusps) :
    (maninCuspTranslate (projectiveModularQuotient g) x).val = mapGL ℝ g • x.val :=
  psl_smul g x.val

@[simp] theorem maninCuspTranslate_one (x : ManinCusps) :
    maninCuspTranslate 1 x = x := by
  exact Subtype.ext (one_smul P x.val)

theorem maninCuspTranslate_mul (a b : P) (x : ManinCusps) :
    maninCuspTranslate (a*b) x = maninCuspTranslate a (maninCuspTranslate b x) := by
  exact Subtype.ext (mul_smul a b x.val)

/-- The canonical action of the projective modular group on its cusps. -/
instance maninCuspsAction : MulAction P ManinCusps where
  smul := maninCuspTranslate
  one_smul := maninCuspTranslate_one
  mul_smul := maninCuspTranslate_mul

@[simp] theorem maninCusp_smul (a : P) (x : ManinCusps) : a • x = maninCuspTranslate a x := rfl

/-- The inversion generator sends the cusp at infinity to zero. -/
theorem maninCusp_inversion : (maninCuspAt projectiveModularS).val = ((0 : ℝ) : OnePoint ℝ) := by
  change projectiveModularS • (∞ : OnePoint ℝ) = _
  rw [psl_smul, smul_infty_eq_ite]
  simp [coe_S]

/-- The rational projective line in Mathlib's actual real cusp model. -/
@[no_expose] def rationalCuspEquiv : OnePoint ℚ ≃ ManinCusps :=
  Equiv.ofBijective
    (fun q ↦ ⟨OnePoint.map (Rat.cast : ℚ → ℝ) q, isCusp_SL2Z_iff.mpr ⟨q, rfl⟩⟩)
    (by
      constructor
      · intro x y h
        have h' := congrArg Subtype.val h
        change OnePoint.map (Rat.cast : ℚ → ℝ) x = OnePoint.map (Rat.cast : ℚ → ℝ) y at h'
        induction x using OnePoint.rec <;> induction y using OnePoint.rec
        · rfl
        · simp at h'
        · simp at h'
        · simp only [OnePoint.map_some, OnePoint.coe_eq_coe] at h'
          norm_cast at h'
          exact congrArg (fun r : ℚ ↦ (r : OnePoint ℚ)) h'
      · intro x
        obtain ⟨q, hq⟩ := isCusp_SL2Z_iff.mp x.property
        exact ⟨q, Subtype.ext hq⟩)

@[simp] theorem rationalCuspEquiv_val (q : OnePoint ℚ) :
    (rationalCuspEquiv q).val = OnePoint.map (Rat.cast : ℚ → ℝ) q := by
  unfold rationalCuspEquiv
  rfl

@[simp] theorem rationalCuspEquiv_infty :
    rationalCuspEquiv OnePoint.infty = maninCuspAt 1 := by
  apply Subtype.ext
  rw [rationalCuspEquiv_val, OnePoint.map_infty, ← map_one projectiveModularQuotient,
    maninCuspAt_integral_val]
  simp

/-- Embed a finite rational coordinate into the actual modular cusps. -/
def rationalManinCusp (r : ℚ) : ManinCusps := rationalCuspEquiv (r : OnePoint ℚ)

@[simp] theorem rationalManinCusp_val (r : ℚ) :
    (rationalManinCusp r).val = ((r : ℝ) : OnePoint ℝ) := by
  rw [rationalManinCusp, rationalCuspEquiv_val, OnePoint.map_some]


end

end TruthMines.Core.NumberTheory.EllipticArithmetic
