import TruthMines.MultiplicativeComplexity.FewGateSeparations
import TruthMines.MultiplicativeComplexity.QuadraticWeight

set_option autoImplicit false

/-!
# Five-gate optimality of quadratic circuits for quadratic maps

We prove in Lean 4 that for every number of inputs `n` and outputs, any map whose coordinates are
quadratic over `𝔽₂` and that is computed by an XOR–AND circuit with `t ≤ 5` AND gates is also
computed by a quadratic circuit with at most `t` AND gates (`qmcLe_of_mcLe_le_five`). This
machine-checks the general five-gate optimality theorem first given in written and finite-search
form in `my-name-is-yu/math` (`research/mul5/small-budget`), using the Walsh-spectrum and
light-fiber readout bounds from `QuadraticWeight`. In particular:

* `noSeparationUpToFiveGatesOnSixInputs` settles `NoSeparationUpToFiveGatesOnSixInputs`, and
* `not_separationWithFiveGates` settles `¬ SeparationWithFiveGates`.

Together with Obuchi's six-gate separation (`separates_Qmap`), five AND gates is the exact global
gate-count threshold below which multiplicative complexity and quadratic multiplicative complexity
coincide on quadratic maps.
-/

namespace TruthMines.MultiplicativeComplexity

open SixVsSeven hiding F
open Finset

/-! ### Wedge-budget submodules -/

theorem wedgeFn_isQuadFn {n : ℕ} (u v : Fin n → F) : IsQuadFn (wedgeFn u v) := by
  have hu : IsAffineFn (linForm u) := by simpa using isAffineFn_const_add_linForm 0 u
  have hv : IsAffineFn (linForm v) := by simpa using isAffineFn_const_add_linForm 0 v
  exact (isQuadFn_mul_affine hu hv).1

def HasWedgeBudget {n : ℕ} (B : Submodule F (Bfn n)) (r : ℕ) : Prop :=
  affSub n ≤ B ∧ B ≤ quadSub n ∧
    ∃ (u v : Fin r → Fin n → F),
      B ≤ affSub n ⊔ Submodule.span F (Set.range (fun k => wedgeFn (u k) (v k)))

theorem hasWedgeBudget_affSub (n : ℕ) : HasWedgeBudget (affSub n) 0 := by
  refine ⟨le_rfl, affSub_le_quadSub n, 0, 0, ?_⟩
  exact le_sup_left

theorem hasWedgeBudget_mono {n : ℕ} {B : Submodule F (Bfn n)} {r t : ℕ}
    (hB : HasWedgeBudget B r) (hrt : r ≤ t) : HasWedgeBudget B t := by
  rcases hB with ⟨haff, hquad, u, v, hle⟩
  let uPad : Fin t → Fin n → F := fun k => if hk : k.val < r then u ⟨k.val, hk⟩ else 0
  let vPad : Fin t → Fin n → F := fun k => if hk : k.val < r then v ⟨k.val, hk⟩ else 0
  refine ⟨haff, hquad, uPad, vPad, le_trans hle (sup_le_sup_left (Submodule.span_mono ?_) _)⟩
  rintro f ⟨j, rfl⟩
  refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hrt⟩, ?_⟩
  simp [uPad, vPad, j.isLt]

theorem hasWedgeBudget_adjoin_one {n : ℕ} {B : Submodule F (Bfn n)} {r : ℕ}
    (hB : HasWedgeBudget B r) (uNew vNew : Fin n → F) :
    HasWedgeBudget (B ⊔ Submodule.span F ({wedgeFn uNew vNew} : Set (Bfn n))) (r + 1) := by
  rcases hB with ⟨haff, hquad, u, v, hle⟩
  refine ⟨le_trans haff le_sup_left, sup_le hquad ?_, Fin.cons uNew u, Fin.cons vNew v, ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact wedgeFn_isQuadFn uNew vNew
  · refine sup_le ?_ ?_
    · refine le_trans hle (sup_le_sup_left (Submodule.span_mono ?_) _)
      rintro f ⟨k, rfl⟩
      exact ⟨k.succ, by simp⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨0, by simp⟩)

theorem hasWedgeBudget_adjoin_two {n : ℕ} {B : Submodule F (Bfn n)} {r : ℕ}
    (hB : HasWedgeBudget B r) (uA vA uB vB : Fin n → F) :
    HasWedgeBudget
      (B ⊔ Submodule.span F ({wedgeFn uA vA} : Set (Bfn n)) ⊔
        Submodule.span F ({wedgeFn uB vB} : Set (Bfn n))) (r + 2) := by
  simpa [Nat.add_assoc] using
    hasWedgeBudget_adjoin_one (hasWedgeBudget_adjoin_one hB uA vA) uB vB

theorem hasWedgeBudget_adjoin_many {n : ℕ} {B : Submodule F (Bfn n)} {r : ℕ}
    (hB : HasWedgeBudget B r) :
    ∀ (m : ℕ) (u v : Fin m → Fin n → F),
      HasWedgeBudget
        (B ⊔ Submodule.span F (Set.range (fun k => wedgeFn (u k) (v k)))) (r + m) := by
  intro m
  induction m with
  | zero =>
    intro u v
    have hempty : Set.range (fun k : Fin 0 => wedgeFn (u k) (v k)) = ∅ := by ext f; simp
    rw [hempty, Submodule.span_empty, sup_bot_eq, Nat.add_zero]
    exact hB
  | succ m ih =>
    intro u v
    let uTail : Fin m → Fin n → F := fun k => u k.succ
    let vTail : Fin m → Fin n → F := fun k => v k.succ
    have hrng : Set.range (fun k : Fin (m + 1) => wedgeFn (u k) (v k)) =
        Set.range (fun k : Fin m => wedgeFn (uTail k) (vTail k)) ∪ {wedgeFn (u 0) (v 0)} := by
      ext f
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, uTail, vTail]
      constructor
      · rintro ⟨k, rfl⟩
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨j, rfl⟩
      · rintro (⟨j, rfl⟩ | rfl)
        · exact ⟨j.succ, rfl⟩
        · exact ⟨0, rfl⟩
    rw [hrng, Submodule.span_union, ← sup_assoc, show r + (m + 1) = (r + m) + 1 by omega]
    exact hasWedgeBudget_adjoin_one (ih uTail vTail) (u 0) (v 0)

/-! ### Prefix gate tower and chronological quadratic cancellations -/

def prefSub {n s : ℕ} (G : Fin s → Bfn n) (m : ℕ) : Submodule F (Bfn n) :=
  affSub n ⊔ Submodule.span F {f : Bfn n | ∃ j : Fin s, j.val < m ∧ f = G j}

theorem prefSub_zero {n s : ℕ} (G : Fin s → Bfn n) : prefSub G 0 = affSub n := by
  unfold prefSub
  have hempty : {f : Bfn n | ∃ j : Fin s, j.val < 0 ∧ f = G j} = ∅ := by ext f; simp
  rw [hempty, Submodule.span_empty, sup_bot_eq]

theorem prefSub_mono {n s : ℕ} (G : Fin s → Bfn n) {mA mB : ℕ} (hle : mA ≤ mB) :
    prefSub G mA ≤ prefSub G mB := by
  refine sup_le_sup_left (Submodule.span_mono ?_) _
  rintro f ⟨j, hj, rfl⟩
  exact ⟨j, lt_of_lt_of_le hj hle, rfl⟩

theorem prefSub_succ {n s : ℕ} (G : Fin s → Bfn n) (k : Fin s) :
    prefSub G (k.val + 1) = prefSub G k.val ⊔ Submodule.span F ({G k} : Set (Bfn n)) := by
  unfold prefSub
  have hset : {f : Bfn n | ∃ j : Fin s, j.val < k.val + 1 ∧ f = G j} =
      {f : Bfn n | ∃ j : Fin s, j.val < k.val ∧ f = G j} ∪ {G k} := by
    ext f
    simp only [Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hlt : j.val < k.val
      · exact Or.inl ⟨j, hlt, rfl⟩
      · have hjk : j = k := Fin.ext (by omega)
        exact Or.inr (congrArg G hjk)
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨k, by omega, rfl⟩
  rw [hset, Submodule.span_union, ← sup_assoc]

theorem mem_G_prefSub {n s : ℕ} (G : Fin s → Bfn n) (k : Fin s) :
    G k ∈ prefSub G (k.val + 1) := by
  rw [prefSub_succ]
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

def HasQuadCancel {n s : ℕ} (G : Fin s → Bfn n) (k : Fin s) : Prop :=
  ∃ prev ∈ prefSub G k.val, IsQuadFn (fun x => G k x + prev x)

noncomputable def cancelPrev {n s : ℕ} {G : Fin s → Bfn n} {k : Fin s}
    (hk : HasQuadCancel G k) : Bfn n :=
  Classical.choose hk

theorem cancelPrev_mem {n s : ℕ} {G : Fin s → Bfn n} {k : Fin s}
    (hk : HasQuadCancel G k) : cancelPrev hk ∈ prefSub G k.val :=
  (Classical.choose_spec hk).1

noncomputable def quadWitness {n s : ℕ} {G : Fin s → Bfn n} {k : Fin s}
    (hk : HasQuadCancel G k) : Bfn n :=
  fun x => G k x + cancelPrev hk x

theorem quadWitness_isQuadFn {n s : ℕ} {G : Fin s → Bfn n} {k : Fin s}
    (hk : HasQuadCancel G k) : IsQuadFn (quadWitness hk) :=
  (Classical.choose_spec hk).2

theorem G_eq_quadWitness_add {n s : ℕ} {G : Fin s → Bfn n} {k : Fin s}
    (hk : HasQuadCancel G k) : G k = quadWitness hk + cancelPrev hk := by
  funext x
  dsimp only [quadWitness, Pi.add_apply]
  linear_combination - f_add_self (cancelPrev hk x)

theorem quadWitness_mem_prefSub {n s : ℕ} {G : Fin s → Bfn n} {k : Fin s}
    (hk : HasQuadCancel G k) : quadWitness hk ∈ prefSub G (k.val + 1) := by
  have h1 : G k ∈ prefSub G (k.val + 1) := mem_G_prefSub G k
  have h2 : cancelPrev hk ∈ prefSub G (k.val + 1) :=
    prefSub_mono G (Nat.le_succ k.val) (cancelPrev_mem hk)
  exact (prefSub G (k.val + 1)).add_mem h1 h2

theorem prefSub_inter_quadSub_le {n s : ℕ} (G : Fin s → Bfn n)
    (B : Submodule F (Bfn n)) (haff : affSub n ≤ B)
    (hwit : ∀ (k : Fin s) (hk : HasQuadCancel G k), quadWitness hk ∈ B) :
    prefSub G s ⊓ quadSub n ≤ B := by
  suffices h : ∀ m : ℕ, m ≤ s → prefSub G m ⊓ quadSub n ≤ B from h s le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    rw [prefSub_zero]
    exact le_trans inf_le_left haff
  | succ m ih =>
    intro hms
    let k : Fin s := ⟨m, hms⟩
    have hm_eq : m + 1 = k.val + 1 := rfl
    rw [hm_eq, prefSub_succ]
    rintro g ⟨hg_sup, hg_quad⟩
    have hg_sup' : g ∈ prefSub G k.val ⊔ Submodule.span F ({G k} : Set (Bfn n)) := hg_sup
    rw [Submodule.mem_sup] at hg_sup'
    obtain ⟨u, hu, v, hv, rfl⟩ := hg_sup'
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    rcases f_zero_or_one c with rfl | rfl
    · simp only [zero_smul, add_zero] at hg_quad ⊢
      exact ih (le_of_lt hms) ⟨hu, hg_quad⟩
    · simp only [one_smul] at hg_quad ⊢
      have hk : HasQuadCancel G k := ⟨u, hu, by
        have heq : (fun x => G k x + u x) = u + G k := funext fun x => by
          simp [Pi.add_apply, add_comm]
        rw [heq]; exact hg_quad⟩
      have hdiff_pref : u + cancelPrev hk ∈ prefSub G m :=
        (prefSub G m).add_mem hu (cancelPrev_mem hk)
      have hdiff_eq : u + cancelPrev hk = (u + G k) + quadWitness hk := by
        funext x
        dsimp only [quadWitness, Pi.add_apply]
        linear_combination - f_add_self (G k x)
      have hdiff_quad : IsQuadFn (u + cancelPrev hk) := by
        rw [hdiff_eq]
        exact isQuadFn_add hg_quad (quadWitness_isQuadFn hk)
      have hdiff_B : u + cancelPrev hk ∈ B := ih (le_of_lt hms) ⟨hdiff_pref, hdiff_quad⟩
      have hsum_eq : u + G k = (u + cancelPrev hk) + quadWitness hk := by
        funext x
        dsimp only [quadWitness, Pi.add_apply]
        linear_combination - f_add_self (cancelPrev hk x)
      rw [hsum_eq]
      exact B.add_mem hdiff_B (hwit k hk)

/-! ### Subspace decomposition and budget extension helpers -/

theorem decomp_one_high {n : ℕ} {B : Submodule F (Bfn n)} {hA f : Bfn n}
    (hf : f ∈ B ⊔ Submodule.span F ({hA} : Set (Bfn n))) :
    ∃ b ∈ B, ∃ c : F, ∀ x, f x = b x + c * hA x := by
  rw [Submodule.mem_sup] at hf
  obtain ⟨b, hb, v, hv, rfl⟩ := hf
  rw [Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  exact ⟨b, hb, c, fun x => by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]⟩

theorem decomp_two_high {n : ℕ} {B : Submodule F (Bfn n)} {hA hB f : Bfn n}
    (hf : f ∈ B ⊔ Submodule.span F ({hA} : Set (Bfn n)) ⊔
      Submodule.span F ({hB} : Set (Bfn n))) :
    ∃ b ∈ B, ∃ cA cB : F, ∀ x, f x = b x + cA * hA x + cB * hB x := by
  rw [Submodule.mem_sup] at hf
  obtain ⟨u, hu, v, hv, rfl⟩ := hf
  rw [Submodule.mem_span_singleton] at hv
  obtain ⟨cB, rfl⟩ := hv
  obtain ⟨b, hb, cA, hu_eq⟩ := decomp_one_high hu
  refine ⟨b, hb, cA, cB, fun x => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu_eq x]

theorem extend_budget_no_error {n s : ℕ} {G L R : Fin s → Bfn n}
    (hG : ∀ r : Fin s, G r = fun x => L r x * R r x)
    (hLR : ∀ r : Fin s, L r ∈ prefSub G r.val ∧ R r ∈ prefSub G r.val)
    {B : Submodule F (Bfn n)} {r : ℕ} (hB : HasWedgeBudget B r)
    (k : Fin s) (hk : HasQuadCancel G k) (hPref : prefSub G k.val ≤ B) :
    ∃ B' : Submodule F (Bfn n),
      B ≤ B' ∧ HasWedgeBudget B' (r + 1) ∧ quadWitness hk ∈ B' ∧ prefSub G (k.val + 1) ≤ B' := by
  have hLk_B : L k ∈ B := hPref (hLR k).1
  have hRk_B : R k ∈ B := hPref (hLR k).2
  have hPrev_B : cancelPrev hk ∈ B := hPref (cancelPrev_mem hk)
  have hGk_quad : IsQuadFn (G k) := by
    rw [G_eq_quadWitness_add hk]
    exact isQuadFn_add (quadWitness_isQuadFn hk) (hB.2.1 hPrev_B)
  have hEmpty : 4 * (∅ : Finset (Fin n → F)).card < 2 ^ n := by
    have := Nat.two_pow_pos n
    simp
  obtain ⟨cL, cR, a, u, v, ha, hdecomp⟩ :=
    lightSupportOneWedgeStep ∅ hEmpty (hB.2.1 hLk_B) (hB.2.1 hRk_B) hGk_quad
      (fun x _ => by rw [hG k])
  let B' : Submodule F (Bfn n) := B ⊔ Submodule.span F ({wedgeFn u v} : Set (Bfn n))
  have hGk_B' : G k ∈ B' := by
    have heq : G k = cL • L k + cR • R k + a + wedgeFn u v := funext fun x => by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdecomp x]
    rw [heq]
    refine B'.add_mem (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    exact B.add_mem (B.add_mem (B.smul_mem cL hLk_B) (B.smul_mem cR hRk_B)) (hB.1 ha)
  have hPref' : prefSub G (k.val + 1) ≤ B' := by
    rw [prefSub_succ]
    refine sup_le (le_trans hPref le_sup_left) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact hGk_B'
  exact ⟨B', le_sup_left, hasWedgeBudget_adjoin_one hB u v,
    hPref' (quadWitness_mem_prefSub hk), hPref'⟩

theorem prefSub_all_quad_budget {n s : ℕ} {G L R : Fin s → Bfn n}
    (hG : ∀ r : Fin s, G r = fun x => L r x * R r x)
    (hLR : ∀ r : Fin s, L r ∈ prefSub G r.val ∧ R r ∈ prefSub G r.val) :
    ∀ (m : ℕ), m ≤ s →
      (∀ k : Fin s, k.val < m → HasQuadCancel G k) →
      ∃ B : Submodule F (Bfn n), HasWedgeBudget B m ∧ prefSub G m ≤ B := by
  intro m
  induction m with
  | zero =>
    intro _ _
    rw [prefSub_zero]
    exact ⟨affSub n, hasWedgeBudget_affSub n, le_rfl⟩
  | succ m ih =>
    intro hms hall
    obtain ⟨B, hB, hPref⟩ := ih (le_of_lt hms) (fun k hk => hall k (Nat.lt_succ_of_lt hk))
    let k : Fin s := ⟨m, hms⟩
    have hk : HasQuadCancel G k := hall k (Nat.lt_succ_self m)
    obtain ⟨B', _, hB', _, hPref'⟩ := extend_budget_no_error hG hLR hB k hk hPref
    exact ⟨B', hB', hPref'⟩

theorem extend_budget_one_high {n s : ℕ} {G L R : Fin s → Bfn n}
    (hG : ∀ r : Fin s, G r = fun x => L r x * R r x)
    (hLR : ∀ r : Fin s, L r ∈ prefSub G r.val ∧ R r ∈ prefSub G r.val)
    {B : Submodule F (Bfn n)} {r : ℕ} (hB : HasWedgeBudget B r)
    {hA : Bfn n} (hhA_wt : 4 * weightFn hA < 2 ^ n)
    (k : Fin s) (hk : HasQuadCancel G k)
    (hPref : prefSub G k.val ≤ B ⊔ Submodule.span F ({hA} : Set (Bfn n))) :
    ∃ B' : Submodule F (Bfn n),
      B ≤ B' ∧ HasWedgeBudget B' (r + 1) ∧ quadWitness hk ∈ B' ∧
      prefSub G (k.val + 1) ≤ B' ⊔ Submodule.span F ({hA} : Set (Bfn n)) := by
  obtain ⟨bL, hbL, cL, hLk_eq⟩ := decomp_one_high (hPref (hLR k).1)
  obtain ⟨bR, hbR, cR, hRk_eq⟩ := decomp_one_high (hPref (hLR k).2)
  obtain ⟨bP, hbP, cP, hPk_eq⟩ := decomp_one_high (hPref (cancelPrev_mem hk))
  let E : Finset (Fin n → F) := Finset.univ.filter (fun x => hA x ≠ 0)
  have hE : 4 * E.card < 2 ^ n := hhA_wt
  let qFn : Bfn n := fun x => quadWitness hk x + bP x
  have hqFn : IsQuadFn qFn := isQuadFn_add (quadWitness_isQuadFn hk) (hB.2.1 hbP)
  have hagree : ∀ x, x ∉ E → qFn x = bL x * bR x := by
    intro x hxE
    have hh0 : hA x = 0 := by
      by_contra hne
      exact hxE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    dsimp only [qFn, quadWitness]
    rw [hPk_eq x, hG k]
    dsimp only
    rw [hLk_eq x, hRk_eq x, hh0]
    simp only [mul_zero, add_zero]
    linear_combination f_add_self (bP x)
  obtain ⟨dL, dR, a, u, v, ha, hdecomp⟩ :=
    lightSupportOneWedgeStep E hE (hB.2.1 hbL) (hB.2.1 hbR) hqFn hagree
  let B' : Submodule F (Bfn n) := B ⊔ Submodule.span F ({wedgeFn u v} : Set (Bfn n))
  have hWit_B' : quadWitness hk ∈ B' := by
    have heq : quadWitness hk = (bP + dL • bL + dR • bR + a) + wedgeFn u v := funext fun x => by
      have hx := hdecomp x
      dsimp only [qFn] at hx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hx - f_add_self (bP x)
    rw [heq]
    refine B'.add_mem (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    exact B.add_mem (B.add_mem (B.add_mem hbP (B.smul_mem dL hbL)) (B.smul_mem dR hbR)) (hB.1 ha)
  have hGk_sup : G k ∈ B' ⊔ Submodule.span F ({hA} : Set (Bfn n)) := by
    have heq : G k = (quadWitness hk + bP) + cP • hA := funext fun x => by
      have h1 := congrFun (G_eq_quadWitness_add hk) x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hPk_eq x] at h1 ⊢
      rw [h1, add_assoc]
    rw [heq]
    refine (B' ⊔ _).add_mem (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨cP, rfl⟩))
    exact B'.add_mem hWit_B' (Submodule.mem_sup_left hbP)
  have hPref' : prefSub G (k.val + 1) ≤ B' ⊔ Submodule.span F ({hA} : Set (Bfn n)) := by
    rw [prefSub_succ]
    refine sup_le (le_trans hPref (sup_le_sup_right le_sup_left _)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact hGk_sup
  exact ⟨B', le_sup_left, hasWedgeBudget_adjoin_one hB u v, hWit_B', hPref'⟩

theorem extend_budget_two_high_error {n s : ℕ} {G L R : Fin s → Bfn n}
    (hG : ∀ r : Fin s, G r = fun x => L r x * R r x)
    (hLR : ∀ r : Fin s, L r ∈ prefSub G r.val ∧ R r ∈ prefSub G r.val)
    {B : Submodule F (Bfn n)} {r : ℕ} (hB : HasWedgeBudget B r)
    {hA hB_fn : Bfn n} (E : Finset (Fin n → F)) (hE : 4 * E.card < 2 ^ n)
    (hZero : ∀ x, x ∉ E → hA x = 0 ∧ hB_fn x = 0)
    (k : Fin s) (hk : HasQuadCancel G k)
    (hPref : prefSub G k.val ≤
      B ⊔ Submodule.span F ({hA} : Set (Bfn n)) ⊔ Submodule.span F ({hB_fn} : Set (Bfn n))) :
    ∃ B' : Submodule F (Bfn n),
      B ≤ B' ∧ HasWedgeBudget B' (r + 1) ∧ quadWitness hk ∈ B' ∧
      prefSub G (k.val + 1) ≤
        B' ⊔ Submodule.span F ({hA} : Set (Bfn n)) ⊔ Submodule.span F ({hB_fn} : Set (Bfn n)) := by
  obtain ⟨bL, hbL, cLA, cLB, hLk_eq⟩ := decomp_two_high (hPref (hLR k).1)
  obtain ⟨bR, hbR, cRA, cRB, hRk_eq⟩ := decomp_two_high (hPref (hLR k).2)
  obtain ⟨bP, hbP, cPA, cPB, hPk_eq⟩ := decomp_two_high (hPref (cancelPrev_mem hk))
  let qFn : Bfn n := fun x => quadWitness hk x + bP x
  have hqFn : IsQuadFn qFn := isQuadFn_add (quadWitness_isQuadFn hk) (hB.2.1 hbP)
  have hagree : ∀ x, x ∉ E → qFn x = bL x * bR x := by
    intro x hxE
    obtain ⟨hhA0, hhB0⟩ := hZero x hxE
    dsimp only [qFn, quadWitness]
    rw [hPk_eq x, hG k]
    dsimp only
    rw [hLk_eq x, hRk_eq x, hhA0, hhB0]
    simp only [mul_zero, add_zero]
    linear_combination f_add_self (bP x)
  obtain ⟨dL, dR, a, u, v, ha, hdecomp⟩ :=
    lightSupportOneWedgeStep E hE (hB.2.1 hbL) (hB.2.1 hbR) hqFn hagree
  let B' : Submodule F (Bfn n) := B ⊔ Submodule.span F ({wedgeFn u v} : Set (Bfn n))
  have hWit_B' : quadWitness hk ∈ B' := by
    have heq : quadWitness hk = (bP + dL • bL + dR • bR + a) + wedgeFn u v := funext fun x => by
      have hx := hdecomp x
      dsimp only [qFn] at hx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hx - f_add_self (bP x)
    rw [heq]
    refine B'.add_mem (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    exact B.add_mem (B.add_mem (B.add_mem hbP (B.smul_mem dL hbL)) (B.smul_mem dR hbR)) (hB.1 ha)
  have hGk_sup : G k ∈
      B' ⊔ Submodule.span F ({hA} : Set (Bfn n)) ⊔ Submodule.span F ({hB_fn} : Set (Bfn n)) := by
    have heq : G k = ((quadWitness hk + bP) + cPA • hA) + cPB • hB_fn := funext fun x => by
      have h1 := congrFun (G_eq_quadWitness_add hk) x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hPk_eq x] at h1 ⊢
      rw [h1]; ring
    rw [heq]
    refine ((B' ⊔ _) ⊔ _).add_mem ?_
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨cPB, rfl⟩))
    refine Submodule.mem_sup_left ((B' ⊔ _).add_mem (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨cPA, rfl⟩)))
    exact B'.add_mem hWit_B' (Submodule.mem_sup_left hbP)
  have hPref' : prefSub G (k.val + 1) ≤
      B' ⊔ Submodule.span F ({hA} : Set (Bfn n)) ⊔ Submodule.span F ({hB_fn} : Set (Bfn n)) := by
    rw [prefSub_succ]
    refine sup_le (le_trans hPref (sup_le_sup_right (sup_le_sup_right le_sup_left _) _)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact hGk_sup
  exact ⟨B', le_sup_left, hasWedgeBudget_adjoin_one hB u v, hWit_B', hPref'⟩

theorem extend_budget_walsh_tail {n s : ℕ} {G L R : Fin s → Bfn n}
    (hG : ∀ r : Fin s, G r = fun x => L r x * R r x)
    (hLR : ∀ r : Fin s, L r ∈ prefSub G r.val ∧ R r ∈ prefSub G r.val)
    {B : Submodule F (Bfn n)} {m : ℕ} (hB : HasWedgeBudget B m) (hPref : prefSub G m ≤ B)
    (j : Fin s) (hmj : m ≤ j.val) (hj : HasQuadCancel G j) :
    ∃ B' : Submodule F (Bfn n),
      B ≤ B' ∧ HasWedgeBudget B' s ∧ quadWitness hj ∈ B' := by
  let r : ℕ := j.val + 1 - m
  let idx : Fin r → Fin s := fun k => ⟨m + k.val, by omega⟩
  let g : Fin r → Bfn n := fun k => G (idx k)
  let l : Fin r → Bfn n := fun k => L (idx k)
  let mFn : Fin r → Bfn n := fun k => R (idx k)
  have hg : ∀ k : Fin r, g k = fun x => l k x * mFn k x := fun k => hG (idx k)
  have hpref_le : ∀ t : ℕ, t ≤ r →
      prefSub G (m + t) ≤
        B ⊔ Submodule.span F {f : Bfn n | ∃ i : Fin r, i.val < t ∧ f = g i} := by
    intro t ht
    unfold prefSub
    refine sup_le (le_trans hB.1 le_sup_left) (Submodule.span_le.mpr ?_)
    rintro f ⟨p, hp, rfl⟩
    by_cases hpm : p.val < m
    · exact Submodule.mem_sup_left (hPref (Submodule.mem_sup_right (Submodule.subset_span ⟨p, hpm, rfl⟩)))
    · have hip : p.val - m < t := by omega
      let i : Fin r := ⟨p.val - m, lt_of_lt_of_le hip ht⟩
      have hpi : idx i = p := Fin.ext (by dsimp [idx, i]; omega)
      refine Submodule.mem_sup_right (Submodule.subset_span ⟨i, hip, ?_⟩)
      dsimp only [g]
      rw [hpi]
  have hlm : ∀ k : Fin r,
      l k ∈ B ⊔ Submodule.span F {f : Bfn n | ∃ i : Fin r, i.val < k.val ∧ f = g i} ∧
      mFn k ∈ B ⊔ Submodule.span F {f : Bfn n | ∃ i : Fin r, i.val < k.val ∧ f = g i} := by
    intro k
    have hle := hpref_le k.val (le_of_lt k.isLt)
    exact ⟨hle (hLR (idx k)).1, hle (hLR (idx k)).2⟩
  have hQmem : quadWitness hj ∈ B ⊔ Submodule.span F (Set.range g) := by
    have hle := hpref_le r le_rfl
    have hmr : m + r = j.val + 1 := by omega
    rw [hmr] at hle
    have hset : {f : Bfn n | ∃ i : Fin r, i.val < r ∧ f = g i} = Set.range g := by
      ext f
      simp only [Set.mem_range]
      exact ⟨fun ⟨i, _, hf⟩ => ⟨i, hf.symm⟩, fun ⟨i, hf⟩ => ⟨i, i.isLt, hf.symm⟩⟩
    rw [hset] at hle
    exact hle (quadWitness_mem_prefSub hj)
  obtain ⟨b, a, u, v, hbB, ha, hQeq⟩ :=
    walsh_readout_wedges hB.2.1 (quadWitness_isQuadFn hj) r g l mFn hg hlm hQmem
  let Bmid : Submodule F (Bfn n) :=
    B ⊔ Submodule.span F (Set.range (fun k => wedgeFn (u k) (v k)))
  have hBmid : HasWedgeBudget Bmid (m + r) := hasWedgeBudget_adjoin_many hB r u v
  have hB' : HasWedgeBudget Bmid s := hasWedgeBudget_mono hBmid (by omega)
  have hWit : quadWitness hj ∈ Bmid := by
    have heq : quadWitness hj = (b + a) + ∑ k : Fin r, wedgeFn (u k) (v k) := funext fun x => by
      simp [Pi.add_apply, Finset.sum_apply, hQeq x, add_assoc]
    rw [heq]
    refine Bmid.add_mem (Submodule.mem_sup_left (B.add_mem hbB (hB.1 ha))) ?_
    refine Submodule.mem_sup_right (Submodule.sum_mem _ fun k _ => ?_)
    exact Submodule.subset_span ⟨k, rfl⟩
  exact ⟨Bmid, le_sup_left, hB', hWit⟩

/-! ### Five-gate prefix budget theorem -/

theorem hasQuadCancel_zero {n s : ℕ} {G L R : Fin s → Bfn n}
    (hG : ∀ r : Fin s, G r = fun x => L r x * R r x)
    (hLR : ∀ r : Fin s, L r ∈ prefSub G r.val ∧ R r ∈ prefSub G r.val)
    (hs : 0 < s) : HasQuadCancel G ⟨0, hs⟩ := by
  refine ⟨0, (prefSub G 0).zero_mem, ?_⟩
  have hL0 : IsAffineFn (L ⟨0, hs⟩) := by
    have h := (hLR ⟨0, hs⟩).1
    rwa [prefSub_zero] at h
  have hR0 : IsAffineFn (R ⟨0, hs⟩) := by
    have h := (hLR ⟨0, hs⟩).2
    rwa [prefSub_zero] at h
  have heq : (fun x => G ⟨0, hs⟩ x + (0 : Bfn n) x) = fun x => L ⟨0, hs⟩ x * R ⟨0, hs⟩ x := by
    funext x; rw [hG ⟨0, hs⟩]; simp
  rw [heq]
  exact (isQuadFn_mul_affine hL0 hR0).1

theorem not_isAffineFn_gate_of_nonredundant {n s : ℕ} {G : Fin s → Bfn n}
    (hNR : ∀ c : Fin s → F, IsAffineFn (fun x => ∑ r : Fin s, c r * G r x) → ∀ r, c r = 0)
    (k : Fin s) : ¬ IsAffineFn (G k) := by
  intro haff
  let c : Fin s → F := fun r => if r = k then 1 else 0
  have h1 := hNR c (by
    have heq : (fun x => ∑ r : Fin s, c r * G r x) = G k := funext fun x => by
      simp [c]
    rw [heq]; exact haff) k
  simp [c] at h1

private theorem f_move_add (w d a : F) (h : w = d + a) : d = w + a := by
  revert w d a h; decide

private theorem two_by_two_kernel_or_row_comb (mZA mZB mOA mOB cA cB : F) :
    (∃ gZ gO : F, (gZ ≠ 0 ∨ gO ≠ 0) ∧
      gZ * mZA + gO * mOA = 0 ∧ gZ * mZB + gO * mOB = 0) ∨
    ((cA = 0 ∧ cB = 0) ∨
      ∃ gZ gO : F, (gZ ≠ 0 ∨ gO ≠ 0) ∧
        gZ * mZA + gO * mOA = cA ∧ gZ * mZB + gO * mOB = cB) := by
  revert mZA mZB mOA mOB cA cB; decide

private theorem two_gate_pair_nonredundant {n s : ℕ} {G : Fin s → Bfn n}
    (hNR : ∀ c : Fin s → F, IsAffineFn (fun x => ∑ r : Fin s, c r * G r x) → ∀ r, c r = 0)
    {i j : Fin s} (hij : i ≠ j) {gI gJ : F}
    (haff : IsAffineFn (fun x => gI * G i x + gJ * G j x)) : gI = 0 ∧ gJ = 0 := by
  let c : Fin s → F := fun r => if r = i then gI else if r = j then gJ else 0
  have hsum : (fun x => ∑ r : Fin s, c r * G r x) =
      fun x => gI * G i x + gJ * G j x := funext fun x => by
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun r : Fin s => c r * G r x)
      (Finset.mem_univ i)
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hsplit2 := Finset.add_sum_erase (Finset.univ.erase i) (fun r : Fin s => c r * G r x)
      hj_mem
    have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, c r * G r x = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have h1 : r ≠ j := (Finset.mem_erase.mp hr).1
      have h2 : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [c, h1, h2]
    rw [hrest, add_zero] at hsplit2
    rw [← hsplit1, ← hsplit2]
    simp [c, hij.symm]
  have hc0 := hNR c (by rw [hsum]; exact haff)
  have hi := hc0 i
  have hj := hc0 j
  simp only [c, ↓reduceIte, hij.symm] at hi hj
  exact ⟨hi, hj⟩

private theorem extend_budget_coupled_step {n s : ℕ} {G L R : Fin s → Bfn n}
    (hG : ∀ r : Fin s, G r = fun x => L r x * R r x)
    (hLR : ∀ r : Fin s, L r ∈ prefSub G r.val ∧ R r ∈ prefSub G r.val)
    {B : Submodule F (Bfn n)} {r : ℕ} (hB : HasWedgeBudget B r)
    {idxA idxB k : Fin s}
    (hlA : L idxA ∈ B) (hmA : R idxA ∈ B)
    {pLB pRB : Bfn n} (hpLB : pLB ∈ B) (hpRB : pRB ∈ B)
    {gL gR : F} (hcoupled : gL ≠ 0 ∨ gR ≠ 0)
    (hGB_eq : ∀ x, G idxB x = (pLB x + gL * G idxA x) * (pRB x + gR * G idxA x))
    (hk : HasQuadCancel G k)
    (hPref : prefSub G k.val ≤
      B ⊔ Submodule.span F ({G idxA} : Set (Bfn n)) ⊔
        Submodule.span F ({G idxB} : Set (Bfn n))) :
    ∃ B' : Submodule F (Bfn n),
      B ≤ B' ∧ HasWedgeBudget B' (r + 2) ∧ quadWitness hk ∈ B' ∧
      prefSub G (k.val + 1) ≤
        B' ⊔ Submodule.span F ({G idxA} : Set (Bfn n)) ⊔
          Submodule.span F ({G idxB} : Set (Bfn n)) := by
  obtain ⟨pLC, hpLC, eLA, eLB, hLk_eq⟩ := decomp_two_high (hPref (hLR k).1)
  obtain ⟨pRC, hpRC, eRA, eRB, hRk_eq⟩ := decomp_two_high (hPref (hLR k).2)
  obtain ⟨bZ, hbZ, aA, aB, hPk_eq⟩ := decomp_two_high (hPref (cancelPrev_mem hk))
  have hQeq : ∀ x,
      let gA := L idxA x * R idxA x
      let gB := (pLB x + gL * gA) * (pRB x + gR * gA)
      let gC := (pLC x + eLA * gA + eLB * gB) * (pRC x + eRA * gA + eRB * gB)
      quadWitness hk x = bZ x + gC + aB * gB + aA * gA := by
    intro x
    dsimp only [quadWitness]
    rw [hPk_eq x, hG k]
    dsimp only
    rw [hLk_eq x, hRk_eq x, hGB_eq x, hG idxA]
    ring
  obtain ⟨b, a, uA, vA, uB, vB, hbB, ha, hdecomp⟩ :=
    three_gate_coupled_readout_wedges hB.2.1 hlA hmA hpLB hpRB hpLC hpRC
      (quadWitness_isQuadFn hk) hcoupled eLA eLB eRA eRB aA aB bZ hbZ hQeq
  let B' : Submodule F (Bfn n) :=
    B ⊔ Submodule.span F ({wedgeFn uA vA} : Set (Bfn n)) ⊔
      Submodule.span F ({wedgeFn uB vB} : Set (Bfn n))
  have hB_le_B' : B ≤ B' := le_trans le_sup_left le_sup_left
  have hB' : HasWedgeBudget B' (r + 2) := hasWedgeBudget_adjoin_two hB uA vA uB vB
  have hWit : quadWitness hk ∈ B' := by
    have heq : quadWitness hk = ((b + a) + wedgeFn uA vA) + wedgeFn uB vB := funext fun x => by
      simp [Pi.add_apply, hdecomp x, add_assoc]
    rw [heq]
    refine B'.add_mem (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    refine (B ⊔ _).add_mem (Submodule.mem_sup_left (B.add_mem hbB (hB.1 ha)))
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  have hGk_sup : G k ∈
      B' ⊔ Submodule.span F ({G idxA} : Set (Bfn n)) ⊔
        Submodule.span F ({G idxB} : Set (Bfn n)) := by
    have heq : G k = ((quadWitness hk + bZ) + aA • G idxA) + aB • G idxB := funext fun x => by
      have h1 := congrFun (G_eq_quadWitness_add hk) x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hPk_eq x] at h1 ⊢
      rw [h1]; ring
    rw [heq]
    refine ((B' ⊔ _) ⊔ _).add_mem ?_
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨aB, rfl⟩))
    refine Submodule.mem_sup_left ((B' ⊔ _).add_mem (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨aA, rfl⟩)))
    exact B'.add_mem hWit (hB_le_B' hbZ)
  have hPref' : prefSub G (k.val + 1) ≤
      B' ⊔ Submodule.span F ({G idxA} : Set (Bfn n)) ⊔
        Submodule.span F ({G idxB} : Set (Bfn n)) := by
    rw [prefSub_succ]
    refine sup_le (le_trans hPref (sup_le_sup_right (sup_le_sup_right hB_le_B' _) _)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact hGk_sup
  exact ⟨B', hB_le_B', hB', hWit, hPref'⟩

theorem prefSub_five_gate_budget {n s : ℕ} (hs : s ≤ 5) (G L R : Fin s → Bfn n)
    (hG : ∀ r : Fin s, G r = fun x => L r x * R r x)
    (hLR : ∀ r : Fin s, L r ∈ prefSub G r.val ∧ R r ∈ prefSub G r.val)
    (hNR : ∀ c : Fin s → F, IsAffineFn (fun x => ∑ r : Fin s, c r * G r x) → ∀ r, c r = 0) :
    ∃ B : Submodule F (Bfn n), HasWedgeBudget B s ∧ prefSub G s ⊓ quadSub n ≤ B := by
  classical
  let badSet : Finset (Fin s) := Finset.univ.filter (fun k => ¬ HasQuadCancel G k)
  by_cases hNoBad : badSet = ∅
  · have hall : ∀ k : Fin s, k.val < s → HasQuadCancel G k := by
      intro k _
      by_contra hnk
      have hmem : k ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnk⟩
      rw [hNoBad] at hmem
      exact Finset.notMem_empty k hmem
    obtain ⟨B, hB, hPref⟩ := prefSub_all_quad_budget hG hLR s le_rfl hall
    exact ⟨B, hB, le_trans inf_le_left hPref⟩
  · have hBad_ne : badSet.Nonempty := Finset.nonempty_iff_ne_empty.mpr hNoBad
    let kFirst : Fin s := badSet.min' hBad_ne
    have hkFirst_mem : kFirst ∈ badSet := Finset.min'_mem badSet hBad_ne
    have hkFirst_not : ¬ HasQuadCancel G kFirst := (Finset.mem_filter.mp hkFirst_mem).2
    have hBefore : ∀ k : Fin s, k.val < kFirst.val → HasQuadCancel G k := by
      intro k hklt
      by_contra hnk
      have hmem : k ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnk⟩
      have hmin : kFirst ≤ k := Finset.min'_le badSet k hmem
      exact not_lt_of_ge hmin hklt
    have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) kFirst.isLt
    have hkFirst_pos : 1 ≤ kFirst.val := by
      by_contra h0
      have hkf0 : kFirst = ⟨0, hs_pos⟩ := Fin.ext (by simp; omega)
      rw [hkf0] at hkFirst_not
      exact hkFirst_not (hasQuadCancel_zero hG hLR hs_pos)
    obtain ⟨Binit, hBinit, hPrefInit⟩ :=
      prefSub_all_quad_budget hG hLR kFirst.val (le_of_lt kFirst.isLt) hBefore
    let afterSet : Finset (Fin s) :=
      Finset.univ.filter (fun j => kFirst.val < j.val ∧ HasQuadCancel G j)
    by_cases hAfterLeOne : afterSet.card ≤ 1
    · have hcase : afterSet.card = 0 ∨ afterSet.card = 1 := by omega
      rcases hcase with hcard0 | hcard1
      · refine ⟨Binit, hasWedgeBudget_mono hBinit (le_of_lt kFirst.isLt),
          prefSub_inter_quadSub_le G Binit hBinit.1 fun k hk => ?_⟩
        rcases lt_trichotomy k.val kFirst.val with hlt | heq | hgt
        · exact hPrefInit (prefSub_mono G (by omega) (quadWitness_mem_prefSub hk))
        · exact absurd hk (by rw [Fin.ext heq]; exact hkFirst_not)
        · have hmem : k ∈ afterSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt, hk⟩
          rw [Finset.card_eq_zero.mp hcard0] at hmem
          exact absurd hmem (Finset.notMem_empty k)
      · obtain ⟨jOnly, hjOnly_eq⟩ := Finset.card_eq_one.mp hcard1
        have hjOnly_mem : jOnly ∈ afterSet := by rw [hjOnly_eq]; exact Finset.mem_singleton_self _
        obtain ⟨hj_gt, hj_quad⟩ := (Finset.mem_filter.mp hjOnly_mem).2
        obtain ⟨B', hBinit_le, hB', hWitJ⟩ :=
          extend_budget_walsh_tail hG hLR hBinit hPrefInit jOnly (le_of_lt hj_gt) hj_quad
        refine ⟨B', hB', prefSub_inter_quadSub_le G B' hB'.1 fun k hk => ?_⟩
        rcases lt_trichotomy k.val kFirst.val with hlt | heq | hgt
        · exact hBinit_le (hPrefInit (prefSub_mono G (by omega) (quadWitness_mem_prefSub hk)))
        · exact absurd hk (by rw [Fin.ext heq]; exact hkFirst_not)
        · have hmem : k ∈ afterSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt, hk⟩
          rw [hjOnly_eq, Finset.mem_singleton] at hmem
          subst hmem
          exact hWitJ
    · have hAfterTwo : 2 ≤ afterSet.card := by omega
      have hCardBound : afterSet.card ≤ s - (kFirst.val + 1) := by
        let emb : {j : Fin s // j ∈ afterSet} ↪ Fin (s - (kFirst.val + 1)) :=
          { toFun := fun j =>
              have hgt := (Finset.mem_filter.mp j.2).2.1
              ⟨j.1.val - (kFirst.val + 1), by omega⟩
            inj' := fun a b hab => by
              have hgtA := (Finset.mem_filter.mp a.2).2.1
              have hgtB := (Finset.mem_filter.mp b.2).2.1
              have hv := congrArg Fin.val hab
              dsimp only at hv
              exact Subtype.ext (Fin.ext (by omega)) }
        have hc := Fintype.card_le_of_embedding emb
        simpa [Fintype.card_coe] using hc
      have hArith : (s = 4 ∧ kFirst.val = 1) ∨ (s = 5 ∧ kFirst.val = 2) ∨
          (s = 5 ∧ kFirst.val = 1) := by omega
      let idxZ : Fin s := ⟨0, hs_pos⟩
      have hLZ_aff : IsAffineFn (L idxZ) := by
        have h := (hLR idxZ).1; rwa [prefSub_zero] at h
      have hRZ_aff : IsAffineFn (R idxZ) := by
        have h := (hLR idxZ).2; rwa [prefSub_zero] at h
      have hGZ_not_aff : ¬ IsAffineFn (G idxZ) := not_isAffineFn_gate_of_nonredundant hNR idxZ
      have hdZ_wt : 4 * weightFn (G idxZ) = 2 ^ n ∧ 0 < weightFn (G idxZ) := by
        rw [hG idxZ]
        exact pure_wedge_weight_eq hLZ_aff hRZ_aff (by rw [← hG idxZ]; exact hGZ_not_aff)
      obtain ⟨aZ, uZ, vZ, haZ, hGZ_w⟩ := affine_mul_one_wedge hLZ_aff hRZ_aff
      let B1 : Submodule F (Bfn n) :=
        affSub n ⊔ Submodule.span F ({wedgeFn uZ vZ} : Set (Bfn n))
      have hB1 : HasWedgeBudget B1 1 := hasWedgeBudget_adjoin_one (hasWedgeBudget_affSub n) uZ vZ
      have hGZ_B1 : G idxZ ∈ B1 := by
        have heq : G idxZ = aZ + wedgeFn uZ vZ := funext fun x => by
          rw [hG idxZ]; exact hGZ_w x
        rw [heq]
        exact B1.add_mem (Submodule.mem_sup_left haZ)
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      have hPref1_B1 : prefSub G 1 ≤ B1 := by
        rw [prefSub_succ G idxZ, prefSub_zero]
        refine sup_le le_sup_left ?_
        rw [Submodule.span_singleton_le_iff_mem]
        exact hGZ_B1
      have hPref1_GZ : prefSub G 1 ≤ affSub n ⊔ Submodule.span F ({G idxZ} : Set (Bfn n)) := by
        rw [prefSub_succ G idxZ, prefSub_zero]
      rcases hArith with ⟨hs4, hkf1⟩ | ⟨hs5, hkf2⟩ | ⟨hs5, hkf1⟩
      · -- Branch A: s = 4, kFirst = 1
        subst hs4
        let idxO : Fin 4 := ⟨1, by decide⟩
        let idxT : Fin 4 := ⟨2, by decide⟩
        let idxTh : Fin 4 := ⟨3, by decide⟩
        have hQC2 : HasQuadCancel G idxT := by
          by_contra hno
          have hsub : afterSet ⊆ {idxTh} := by
            intro j hj
            obtain ⟨hgt, hjq⟩ := (Finset.mem_filter.mp hj).2
            have hjv : j.val = 2 ∨ j.val = 3 := by omega
            rcases hjv with h2 | h3
            · exact absurd hjq (by rw [show j = idxT from Fin.ext h2]; exact hno)
            · rw [Finset.mem_singleton]; exact Fin.ext h3
          have hle1 := Finset.card_le_card hsub
          simp at hle1; omega
        have hQC3 : HasQuadCancel G idxTh := by
          by_contra hno
          have hsub : afterSet ⊆ {idxT} := by
            intro j hj
            obtain ⟨hgt, hjq⟩ := (Finset.mem_filter.mp hj).2
            have hjv : j.val = 2 ∨ j.val = 3 := by omega
            rcases hjv with h2 | h3
            · rw [Finset.mem_singleton]; exact Fin.ext h2
            · exact absurd hjq (by rw [show j = idxTh from Fin.ext h3]; exact hno)
          have hle1 := Finset.card_le_card hsub
          simp at hle1; omega
        obtain ⟨aLO, haLO, cLO, hLO_eq⟩ := decomp_one_high (hPref1_GZ (hLR idxO).1)
        obtain ⟨aRO, haRO, cRO, hRO_eq⟩ := decomp_one_high (hPref1_GZ (hLR idxO).2)
        obtain ⟨hA, aO, _, cDO, uO, vO, haO, _, hhA_wt8, _, hGO_anc, _⟩ :=
          gate_one_light_anchor hdZ_wt.1 haLO haRO cLO cRO
        have hhA_wt4 : 4 * weightFn hA < 2 ^ n := by
          have := Nat.two_pow_pos n; omega
        let B2 : Submodule F (Bfn n) := B1 ⊔ Submodule.span F ({wedgeFn uO vO} : Set (Bfn n))
        have hB2 : HasWedgeBudget B2 2 := hasWedgeBudget_adjoin_one hB1 uO vO
        have hPref2 : prefSub G 2 ≤ B2 ⊔ Submodule.span F ({hA} : Set (Bfn n)) := by
          rw [prefSub_succ G idxO]
          refine sup_le (le_trans hPref1_B1 (le_trans le_sup_left le_sup_left)) ?_
          rw [Submodule.span_singleton_le_iff_mem]
          have hGO_eq : G idxO = (cDO • G idxZ + aO + wedgeFn uO vO) + hA := funext fun x => by
            rw [hG idxO]; dsimp only
            rw [hLO_eq x, hRO_eq x]
            have hanc := hGO_anc x
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            linear_combination (by ring : (aLO x + cLO * G idxZ x) * (aRO x + cRO * G idxZ x) =
              (cLO * G idxZ x + aLO x) * (cRO * G idxZ x + aRO x)) + hanc
          rw [hGO_eq]
          refine (B2 ⊔ _).add_mem (Submodule.mem_sup_left ?_)
            (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
          refine B2.add_mem (Submodule.mem_sup_left (B1.add_mem (B1.smul_mem cDO hGZ_B1) (hB1.1 haO)))
            (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
        obtain ⟨B3, hB2_le, hB3, hWit2, hPref3⟩ :=
          extend_budget_one_high hG hLR hB2 hhA_wt4 idxT hQC2 hPref2
        obtain ⟨B4, hB3_le, hB4, hWit3, _⟩ :=
          extend_budget_one_high hG hLR hB3 hhA_wt4 idxTh hQC3 hPref3
        refine ⟨B4, hB4, prefSub_inter_quadSub_le G B4 hB4.1 fun k hk => ?_⟩
        fin_cases k
        · exact hB3_le (hB2_le (Submodule.mem_sup_left (hPref1_B1 (quadWitness_mem_prefSub hk))))
        · exact absurd hk (by rw [show (⟨1, _⟩ : Fin 4) = kFirst from Fin.ext hkf1.symm]; exact hkFirst_not)
        · exact hB3_le hWit2
        · exact hWit3
      · -- Branch B: s = 5, kFirst = 2
        subst hs5
        let idxO : Fin 5 := ⟨1, by decide⟩
        let idxT : Fin 5 := ⟨2, by decide⟩
        let idxTh : Fin 5 := ⟨3, by decide⟩
        let idxFo : Fin 5 := ⟨4, by decide⟩
        have hQC1 : HasQuadCancel G idxO := hBefore idxO (by show 1 < kFirst.val; omega)
        have hQC3 : HasQuadCancel G idxTh := by
          by_contra hno
          have hsub : afterSet ⊆ {idxFo} := by
            intro j hj
            obtain ⟨hgt, hjq⟩ := (Finset.mem_filter.mp hj).2
            have hjv : j.val = 3 ∨ j.val = 4 := by omega
            rcases hjv with h3 | h4
            · exact absurd hjq (by rw [show j = idxTh from Fin.ext h3]; exact hno)
            · rw [Finset.mem_singleton]; exact Fin.ext h4
          have hle1 := Finset.card_le_card hsub
          simp at hle1; omega
        have hQC4 : HasQuadCancel G idxFo := by
          by_contra hno
          have hsub : afterSet ⊆ {idxTh} := by
            intro j hj
            obtain ⟨hgt, hjq⟩ := (Finset.mem_filter.mp hj).2
            have hjv : j.val = 3 ∨ j.val = 4 := by omega
            rcases hjv with h3 | h4
            · rw [Finset.mem_singleton]; exact Fin.ext h3
            · exact absurd hjq (by rw [show j = idxFo from Fin.ext h4]; exact hno)
          have hle1 := Finset.card_le_card hsub
          simp at hle1; omega
        obtain ⟨B2raw, _, hB2raw, _, hPref2_raw⟩ :=
          extend_budget_no_error hG hLR hB1 idxO hQC1 hPref1_B1
        rcases hB2raw with ⟨_, _, uTwo, vTwo, hB2_span⟩
        let wA : Bfn n := wedgeFn (uTwo 0) (vTwo 0)
        let wB : Bfn n := wedgeFn (uTwo 1) (vTwo 1)
        let B2 : Submodule F (Bfn n) :=
          affSub n ⊔ Submodule.span F ({wA} : Set (Bfn n)) ⊔
            Submodule.span F ({wB} : Set (Bfn n))
        have hB2 : HasWedgeBudget B2 2 :=
          hasWedgeBudget_adjoin_two (hasWedgeBudget_affSub n) (uTwo 0) (vTwo 0) (uTwo 1) (vTwo 1)
        have hPref2_B2 : prefSub G 2 ≤ B2 := by
          refine le_trans hPref2_raw (le_trans hB2_span ?_)
          refine sup_le (le_trans le_sup_left le_sup_left) (Submodule.span_le.mpr ?_)
          rintro f ⟨k, rfl⟩
          fin_cases k
          · exact Submodule.mem_sup_left
              (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
          · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
        have hGZ_B2 : G idxZ ∈ B2 := hPref2_B2 (prefSub_mono G (by decide : 1 ≤ 2) (mem_G_prefSub G idxZ))
        have hGO_B2 : G idxO ∈ B2 := hPref2_B2 (mem_G_prefSub G idxO)
        obtain ⟨aGZ, haGZ, mZA, mZB, hGZ_dec⟩ := decomp_two_high hGZ_B2
        obtain ⟨aGO, haGO, mOA, mOB, hGO_dec⟩ := decomp_two_high hGO_B2
        have hZO_ne : idxZ ≠ idxO := fun h => by
          have hv := congrArg Fin.val h; dsimp [idxZ, idxO] at hv; omega
        have hind_w : ∀ cA cB : F,
            IsAffineFn (fun x => cA * (linForm (uTwo 0) x * linForm (vTwo 0) x) +
              cB * (linForm (uTwo 1) x * linForm (vTwo 1) x)) →
            cA = 0 ∧ cB = 0 := by
          intro cA cB haff_w
          rcases two_by_two_kernel_or_row_comb mZA mZB mOA mOB cA cB with
            ⟨gZ, gO, hg_ne, hkerA, hkerB⟩ | (hzero | ⟨gZ, gO, hg_ne, hcombA, hcombB⟩)
          · exfalso
            have haff_G : IsAffineFn (fun x => gZ * G idxZ x + gO * G idxO x) := by
              have heq : (fun x => gZ * G idxZ x + gO * G idxO x) =
                  fun x => gZ * aGZ x + gO * aGO x := funext fun x => by
                rw [hGZ_dec x, hGO_dec x]
                have hr : gZ * (aGZ x + mZA * wA x + mZB * wB x) +
                    gO * (aGO x + mOA * wA x + mOB * wB x) =
                    (gZ * aGZ x + gO * aGO x) + (gZ * mZA + gO * mOA) * wA x +
                      (gZ * mZB + gO * mOB) * wB x := by ring
                rw [hr, hkerA, hkerB]; ring
              rw [heq]
              exact isAffineFn_add ((affSub n).smul_mem gZ haGZ) ((affSub n).smul_mem gO haGO)
            obtain ⟨hgZ0, hgO0⟩ := two_gate_pair_nonredundant hNR hZO_ne haff_G
            rcases hg_ne with h | h
            · exact h hgZ0
            · exact h hgO0
          · exact hzero
          · exfalso
            have haff_G : IsAffineFn (fun x => gZ * G idxZ x + gO * G idxO x) := by
              have heq : (fun x => gZ * G idxZ x + gO * G idxO x) =
                  fun x => (gZ * aGZ x + gO * aGO x) +
                    (cA * (linForm (uTwo 0) x * linForm (vTwo 0) x) +
                      cB * (linForm (uTwo 1) x * linForm (vTwo 1) x)) := funext fun x => by
                rw [hGZ_dec x, hGO_dec x]
                dsimp only [wA, wB, wedgeFn]
                rw [← hcombA, ← hcombB]; ring
              rw [heq]
              exact isAffineFn_add
                (isAffineFn_add ((affSub n).smul_mem gZ haGZ) ((affSub n).smul_mem gO haGO))
                haff_w
            obtain ⟨hgZ0, hgO0⟩ := two_gate_pair_nonredundant hNR hZO_ne haff_G
            rcases hg_ne with h | h
            · exact h hgZ0
            · exact h hgO0
        have hlin0 : IsAffineFn (linForm (uTwo 0)) := by simpa using isAffineFn_const_add_linForm 0 (uTwo 0)
        have hlin1 : IsAffineFn (linForm (vTwo 0)) := by simpa using isAffineFn_const_add_linForm 0 (vTwo 0)
        have hlin2 : IsAffineFn (linForm (uTwo 1)) := by simpa using isAffineFn_const_add_linForm 0 (uTwo 1)
        have hlin3 : IsAffineFn (linForm (vTwo 1)) := by simpa using isAffineFn_const_add_linForm 0 (vTwo 1)
        obtain ⟨dA, dB, aWA, aWB, _, _, haWA, haWB, hwA_eq, hwB_eq, hdA_wt, hdB_wt, hinter⟩ :=
          two_blades_inter_pos hlin0 hlin1 hlin2 hlin3 hind_w
        have hdA_B2 : dA ∈ B2 := by
          have heq : dA = wA + aWA := funext fun x => by
            simp only [Pi.add_apply, wA, wedgeFn]
            exact f_move_add _ _ _ (hwA_eq x)
          rw [heq]
          exact B2.add_mem
            (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))
            (hB2.1 haWA)
        have hdB_B2 : dB ∈ B2 := by
          have heq : dB = wB + aWB := funext fun x => by
            simp only [Pi.add_apply, wB, wedgeFn]
            exact f_move_add _ _ _ (hwB_eq x)
          rw [heq]
          exact B2.add_mem
            (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
            (hB2.1 haWB)
        have hB2_d : B2 ≤ affSub n ⊔ Submodule.span F ({dA} : Set (Bfn n)) ⊔
            Submodule.span F ({dB} : Set (Bfn n)) := by
          refine sup_le (sup_le (le_trans le_sup_left le_sup_left) ?_) ?_
          · rw [Submodule.span_singleton_le_iff_mem]
            have heq : wA = aWA + dA := funext fun x => by
              simp only [Pi.add_apply, wA, wedgeFn, hwA_eq x, add_comm]
            rw [heq]
            exact ((affSub n ⊔ _) ⊔ _).add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left haWA))
              (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))
          · rw [Submodule.span_singleton_le_iff_mem]
            have heq : wB = aWB + dB := funext fun x => by
              simp only [Pi.add_apply, wB, wedgeFn, hwB_eq x, add_comm]
            rw [heq]
            exact ((affSub n ⊔ _) ⊔ _).add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left haWB))
              (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
        obtain ⟨aLT, haLT, lAT, lBT, hLT_eq⟩ := decomp_two_high (hB2_d (hPref2_B2 (hLR idxT).1))
        obtain ⟨aRT, haRT, rAT, rBT, hRT_eq⟩ := decomp_two_high (hB2_d (hPref2_B2 (hLR idxT).2))
        obtain ⟨hA, aT, cAT, cBT, uT, vT, haT, hhA_wt4, hGT_anc⟩ :=
          gate_two_light_anchor hdA_wt hdB_wt hinter haLT haRT lAT lBT rAT rBT
        let B3 : Submodule F (Bfn n) := B2 ⊔ Submodule.span F ({wedgeFn uT vT} : Set (Bfn n))
        have hB3 : HasWedgeBudget B3 3 := hasWedgeBudget_adjoin_one hB2 uT vT
        have hPref3 : prefSub G 3 ≤ B3 ⊔ Submodule.span F ({hA} : Set (Bfn n)) := by
          rw [prefSub_succ G idxT]
          refine sup_le (le_trans hPref2_B2 (le_trans le_sup_left le_sup_left)) ?_
          rw [Submodule.span_singleton_le_iff_mem]
          have hGT_eq : G idxT = ((cAT • dA + cBT • dB + aT) + wedgeFn uT vT) + hA := funext fun x => by
            rw [hG idxT]; dsimp only
            rw [hLT_eq x, hRT_eq x]
            have hanc := hGT_anc x
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            linear_combination (by ring : (aLT x + lAT * dA x + lBT * dB x) *
              (aRT x + rAT * dA x + rBT * dB x) =
              (lAT * dA x + lBT * dB x + aLT x) * (rAT * dA x + rBT * dB x + aRT x)) + hanc
          rw [hGT_eq]
          refine (B3 ⊔ _).add_mem (Submodule.mem_sup_left ?_)
            (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
          refine B3.add_mem (Submodule.mem_sup_left ?_)
            (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
          exact B2.add_mem (B2.add_mem (B2.smul_mem cAT hdA_B2) (B2.smul_mem cBT hdB_B2)) (hB2.1 haT)
        obtain ⟨B4, hB3_le, hB4, hWit3, hPref4⟩ :=
          extend_budget_one_high hG hLR hB3 hhA_wt4 idxTh hQC3 hPref3
        obtain ⟨B5, hB4_le, hB5, hWit4, _⟩ :=
          extend_budget_one_high hG hLR hB4 hhA_wt4 idxFo hQC4 hPref4
        refine ⟨B5, hB5, prefSub_inter_quadSub_le G B5 hB5.1 fun k hk => ?_⟩
        fin_cases k
        · exact hB4_le (hB3_le (Submodule.mem_sup_left
            (hPref2_B2 (prefSub_mono G (by decide : 1 ≤ 2) (quadWitness_mem_prefSub hk)))))
        · exact hB4_le (hB3_le (Submodule.mem_sup_left (hPref2_B2 (quadWitness_mem_prefSub hk))))
        · exact absurd hk (by rw [show (⟨2, _⟩ : Fin 5) = kFirst from Fin.ext hkf2.symm]; exact hkFirst_not)
        · exact hB4_le hWit3
        · exact hWit4
      · -- Branch C: s = 5, kFirst = 1
        subst hs5
        let idxO : Fin 5 := ⟨1, by decide⟩
        let idxT : Fin 5 := ⟨2, by decide⟩
        let idxTh : Fin 5 := ⟨3, by decide⟩
        let idxFo : Fin 5 := ⟨4, by decide⟩
        by_cases hQC2 : HasQuadCancel G idxT
        · by_cases hQC3 : HasQuadCancel G idxTh
          · -- Subbranch C1: HasQuadCancel 2 and HasQuadCancel 3
            obtain ⟨aLO, haLO, cLO, hLO_eq⟩ := decomp_one_high (hPref1_GZ (hLR idxO).1)
            obtain ⟨aRO, haRO, cRO, hRO_eq⟩ := decomp_one_high (hPref1_GZ (hLR idxO).2)
            obtain ⟨hA, aO, _, cDO, uO, vO, haO, _, hhA_wt8, _, hGO_anc, _⟩ :=
              gate_one_light_anchor hdZ_wt.1 haLO haRO cLO cRO
            have hhA_wt4 : 4 * weightFn hA < 2 ^ n := by
              have := Nat.two_pow_pos n; omega
            let B2 : Submodule F (Bfn n) := B1 ⊔ Submodule.span F ({wedgeFn uO vO} : Set (Bfn n))
            have hB2 : HasWedgeBudget B2 2 := hasWedgeBudget_adjoin_one hB1 uO vO
            have hPref2 : prefSub G 2 ≤ B2 ⊔ Submodule.span F ({hA} : Set (Bfn n)) := by
              rw [prefSub_succ G idxO]
              refine sup_le (le_trans hPref1_B1 (le_trans le_sup_left le_sup_left)) ?_
              rw [Submodule.span_singleton_le_iff_mem]
              have hGO_eq : G idxO = (cDO • G idxZ + aO + wedgeFn uO vO) + hA := funext fun x => by
                rw [hG idxO]; dsimp only
                rw [hLO_eq x, hRO_eq x]
                have hanc := hGO_anc x
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                linear_combination (by ring : (aLO x + cLO * G idxZ x) * (aRO x + cRO * G idxZ x) =
                  (cLO * G idxZ x + aLO x) * (cRO * G idxZ x + aRO x)) + hanc
              rw [hGO_eq]
              refine (B2 ⊔ _).add_mem (Submodule.mem_sup_left ?_)
                (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
              refine B2.add_mem (Submodule.mem_sup_left (B1.add_mem (B1.smul_mem cDO hGZ_B1) (hB1.1 haO)))
                (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
            obtain ⟨B3, hB2_le, hB3, hWit2, hPref3⟩ :=
              extend_budget_one_high hG hLR hB2 hhA_wt4 idxT hQC2 hPref2
            obtain ⟨B4, hB3_le, hB4, hWit3, hPref4⟩ :=
              extend_budget_one_high hG hLR hB3 hhA_wt4 idxTh hQC3 hPref3
            by_cases hQC4 : HasQuadCancel G idxFo
            · obtain ⟨B5, hB4_le, hB5, hWit4, _⟩ :=
                extend_budget_one_high hG hLR hB4 hhA_wt4 idxFo hQC4 hPref4
              refine ⟨B5, hB5, prefSub_inter_quadSub_le G B5 hB5.1 fun k hk => ?_⟩
              fin_cases k
              · exact hB4_le (hB3_le (hB2_le (Submodule.mem_sup_left (hPref1_B1 (quadWitness_mem_prefSub hk)))))
              · exact absurd hk (by rw [show (⟨1, _⟩ : Fin 5) = kFirst from Fin.ext hkf1.symm]; exact hkFirst_not)
              · exact hB4_le (hB3_le hWit2)
              · exact hB4_le hWit3
              · exact hWit4
            · refine ⟨B4, hasWedgeBudget_mono hB4 (by decide),
                prefSub_inter_quadSub_le G B4 hB4.1 fun k hk => ?_⟩
              fin_cases k
              · exact hB3_le (hB2_le (Submodule.mem_sup_left (hPref1_B1 (quadWitness_mem_prefSub hk))))
              · exact absurd hk (by rw [show (⟨1, _⟩ : Fin 5) = kFirst from Fin.ext hkf1.symm]; exact hkFirst_not)
              · exact hB3_le hWit2
              · exact hWit3
              · exact absurd hk hQC4
          · -- Subbranch C2: HasQuadCancel 2 and ¬ HasQuadCancel 3 -> HasQuadCancel 4
            have hQC4 : HasQuadCancel G idxFo := by
              by_contra hno
              have hsub : afterSet ⊆ {idxT} := by
                intro j hj
                obtain ⟨hgt, hjq⟩ := (Finset.mem_filter.mp hj).2
                have hjv : j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
                rcases hjv with h2 | h3 | h4
                · rw [Finset.mem_singleton]; exact Fin.ext h2
                · exact absurd hjq (by rw [show j = idxTh from Fin.ext h3]; exact hQC3)
                · exact absurd hjq (by rw [show j = idxFo from Fin.ext h4]; exact hno)
              have hle1 := Finset.card_le_card hsub
              simp at hle1; omega
            obtain ⟨aLO, haLO, cLO, hLO_eq⟩ := decomp_one_high (hPref1_GZ (hLR idxO).1)
            obtain ⟨aRO, haRO, cRO, hRO_eq⟩ := decomp_one_high (hPref1_GZ (hLR idxO).2)
            obtain ⟨hA, aO, rAO, cDO, uO, vO, haO, hrAO, hhA_wt8, hhA_fac_eq, hGO_anc, _⟩ :=
              gate_one_light_anchor hdZ_wt.1 haLO haRO cLO cRO
            have hhA_wt4 : 4 * weightFn hA < 2 ^ n := by
              have := Nat.two_pow_pos n; omega
            let B2 : Submodule F (Bfn n) := B1 ⊔ Submodule.span F ({wedgeFn uO vO} : Set (Bfn n))
            have hB2 : HasWedgeBudget B2 2 := hasWedgeBudget_adjoin_one hB1 uO vO
            have hPref2 : prefSub G 2 ≤ B2 ⊔ Submodule.span F ({hA} : Set (Bfn n)) := by
              rw [prefSub_succ G idxO]
              refine sup_le (le_trans hPref1_B1 (le_trans le_sup_left le_sup_left)) ?_
              rw [Submodule.span_singleton_le_iff_mem]
              have hGO_eq : G idxO = (cDO • G idxZ + aO + wedgeFn uO vO) + hA := funext fun x => by
                rw [hG idxO]; dsimp only
                rw [hLO_eq x, hRO_eq x]
                have hanc := hGO_anc x
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                linear_combination (by ring : (aLO x + cLO * G idxZ x) * (aRO x + cRO * G idxZ x) =
                  (cLO * G idxZ x + aLO x) * (cRO * G idxZ x + aRO x)) + hanc
              rw [hGO_eq]
              refine (B2 ⊔ _).add_mem (Submodule.mem_sup_left ?_)
                (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
              refine B2.add_mem (Submodule.mem_sup_left (B1.add_mem (B1.smul_mem cDO hGZ_B1) (hB1.1 haO)))
                (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
            obtain ⟨B3, hB2_le, hB3, hWit2, hPref3⟩ :=
              extend_budget_one_high hG hLR hB2 hhA_wt4 idxT hQC2 hPref2
            have hPref4_sup : prefSub G 4 ≤
                B3 ⊔ Submodule.span F ({hA} : Set (Bfn n)) ⊔
                  Submodule.span F ({G idxTh} : Set (Bfn n)) := by
              rw [prefSub_succ G idxTh]
              exact sup_le_sup_right hPref3 _
            obtain ⟨pLB, hpLB, gL, hLTh_eq⟩ := decomp_one_high (hPref3 (hLR idxTh).1)
            obtain ⟨pRB, hpRB, gR, hRTh_eq⟩ := decomp_one_high (hPref3 (hLR idxTh).2)
            obtain ⟨pLC, hpLC, dL, eL, hLFo_eq⟩ := decomp_two_high (hPref4_sup (hLR idxFo).1)
            obtain ⟨pRC, hpRC, dR, eR, hRFo_eq⟩ := decomp_two_high (hPref4_sup (hLR idxFo).2)
            obtain ⟨bZ, hbZ, mA, mB, hPFo_eq⟩ := decomp_two_high (hPref4_sup (cancelPrev_mem hQC4))
            have hGZ_B3 : G idxZ ∈ B3 := hB2_le (Submodule.mem_sup_left hGZ_B1)
            have hhA_fac : ∃ lA rA : Bfn n, lA ∈ B3 ∧ rA ∈ B3 ∧ ∀ x, hA x = lA x * rA x :=
              ⟨G idxZ, rAO, hGZ_B3, hB3.1 hrAO, hhA_fac_eq⟩
            have hQ4eq : ∀ x,
                let gB := (pLB x + gL * hA x) * (pRB x + gR * hA x)
                let gC := (pLC x + dL * hA x + eL * gB) * (pRC x + dR * hA x + eR * gB)
                quadWitness hQC4 x = bZ x + gC + mB * gB + mA * hA x := by
              intro x
              dsimp only [quadWitness]
              rw [hPFo_eq x, hG idxFo]; dsimp only
              rw [hLFo_eq x, hRFo_eq x, hG idxTh]; dsimp only
              rw [hLTh_eq x, hRTh_eq x]
              ring
            obtain ⟨b, a, uA, vA, uB, vB, hbB, ha, hdecomp4⟩ :=
              two_gate_mixed_readout_wedges hB3.2.1 hhA_wt8 hpLB hpRB hpLC hpRC
                (quadWitness_isQuadFn hQC4) gL gR dL dR eL eR mB mA bZ hbZ hhA_fac hQ4eq
            let B5 : Submodule F (Bfn n) :=
              B3 ⊔ Submodule.span F ({wedgeFn uA vA} : Set (Bfn n)) ⊔
                Submodule.span F ({wedgeFn uB vB} : Set (Bfn n))
            have hB3_le : B3 ≤ B5 := le_trans le_sup_left le_sup_left
            have hB5 : HasWedgeBudget B5 5 := hasWedgeBudget_adjoin_two hB3 uA vA uB vB
            have hWit4 : quadWitness hQC4 ∈ B5 := by
              have heq : quadWitness hQC4 = ((b + a) + wedgeFn uA vA) + wedgeFn uB vB :=
                funext fun x => by simp [Pi.add_apply, hdecomp4 x, add_assoc]
              rw [heq]
              refine B5.add_mem (Submodule.mem_sup_left ?_)
                (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
              refine (B3 ⊔ _).add_mem (Submodule.mem_sup_left (B3.add_mem hbB (hB3.1 ha)))
                (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
            refine ⟨B5, hB5, prefSub_inter_quadSub_le G B5 hB5.1 fun k hk => ?_⟩
            fin_cases k
            · exact hB3_le (hB2_le (Submodule.mem_sup_left (hPref1_B1 (quadWitness_mem_prefSub hk))))
            · exact absurd hk (by rw [show (⟨1, _⟩ : Fin 5) = kFirst from Fin.ext hkf1.symm]; exact hkFirst_not)
            · exact hB3_le hWit2
            · exact absurd hk hQC3
            · exact hWit4
        · -- Subbranch C3: ¬ HasQuadCancel 2 -> both HasQuadCancel 3 and HasQuadCancel 4
          have hQC3 : HasQuadCancel G idxTh := by
            by_contra hno
            have hsub : afterSet ⊆ {idxFo} := by
              intro j hj
              obtain ⟨hgt, hjq⟩ := (Finset.mem_filter.mp hj).2
              have hjv : j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
              rcases hjv with h2 | h3 | h4
              · exact absurd hjq (by rw [show j = idxT from Fin.ext h2]; exact hQC2)
              · exact absurd hjq (by rw [show j = idxTh from Fin.ext h3]; exact hno)
              · rw [Finset.mem_singleton]; exact Fin.ext h4
            have hle1 := Finset.card_le_card hsub
            simp at hle1; omega
          have hQC4 : HasQuadCancel G idxFo := by
            by_contra hno
            have hsub : afterSet ⊆ {idxTh} := by
              intro j hj
              obtain ⟨hgt, hjq⟩ := (Finset.mem_filter.mp hj).2
              have hjv : j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
              rcases hjv with h2 | h3 | h4
              · exact absurd hjq (by rw [show j = idxT from Fin.ext h2]; exact hQC2)
              · rw [Finset.mem_singleton]; exact Fin.ext h3
              · exact absurd hjq (by rw [show j = idxFo from Fin.ext h4]; exact hno)
            have hle1 := Finset.card_le_card hsub
            simp at hle1; omega
          have hPref2_GO : prefSub G 2 ≤ B1 ⊔ Submodule.span F ({G idxO} : Set (Bfn n)) := by
            rw [prefSub_succ G idxO]
            exact sup_le_sup_right hPref1_B1 _
          obtain ⟨pLB, hpLB, gL, hLT_eq⟩ := decomp_one_high (hPref2_GO (hLR idxT).1)
          obtain ⟨pRB, hpRB, gR, hRT_eq⟩ := decomp_one_high (hPref2_GO (hLR idxT).2)
          by_cases hg0 : gL = 0 ∧ gR = 0
          · -- Low-operand subcase
            obtain ⟨aLO, haLO, cLO, hLO_eq⟩ := decomp_one_high (hPref1_GZ (hLR idxO).1)
            obtain ⟨aRO, haRO, cRO, hRO_eq⟩ := decomp_one_high (hPref1_GZ (hLR idxO).2)
            have hB1_GZ : B1 ≤ affSub n ⊔ Submodule.span F ({G idxZ} : Set (Bfn n)) := by
              refine sup_le le_sup_left ?_
              rw [Submodule.span_singleton_le_iff_mem]
              have heq : wedgeFn uZ vZ = G idxZ + aZ := funext fun x => by
                have h1 : G idxZ x = wedgeFn uZ vZ x + aZ x := by
                  rw [hG idxZ]; dsimp only; rw [hGZ_w x, add_comm]
                simp only [Pi.add_apply]
                exact f_move_add _ _ _ h1
              rw [heq]
              exact (affSub n ⊔ _).add_mem
                (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
                (Submodule.mem_sup_left haZ)
            obtain ⟨aLT, haLT, cLT, hpLB_eq⟩ := decomp_one_high (hB1_GZ hpLB)
            obtain ⟨aRT, haRT, cRT, hpRB_eq⟩ := decomp_one_high (hB1_GZ hpRB)
            obtain ⟨hA, hB_fn, aA, aB, cA, cB, uA, vA, uB, vB, E,
                haA, haB, hE_wt, hE_zero, hGO_anc, hGT_anc⟩ :=
              gate_one_two_low_joint_light_anchor hdZ_wt.1 hdZ_wt.2 haLO haRO haLT haRT
                cLO cRO cLT cRT
            let B3 : Submodule F (Bfn n) :=
              B1 ⊔ Submodule.span F ({wedgeFn uA vA} : Set (Bfn n)) ⊔
                Submodule.span F ({wedgeFn uB vB} : Set (Bfn n))
            have hB1_le_B3 : B1 ≤ B3 := le_trans le_sup_left le_sup_left
            have hB3 : HasWedgeBudget B3 3 := hasWedgeBudget_adjoin_two hB1 uA vA uB vB
            have hGO_sup : G idxO ∈
                B3 ⊔ Submodule.span F ({hA} : Set (Bfn n)) ⊔
                  Submodule.span F ({hB_fn} : Set (Bfn n)) := by
              have heq : G idxO = ((cA • G idxZ + aA + wedgeFn uA vA) + hA) := funext fun x => by
                rw [hG idxO]; dsimp only
                rw [hLO_eq x, hRO_eq x]
                have hanc := hGO_anc x
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                linear_combination (by ring : (aLO x + cLO * G idxZ x) * (aRO x + cRO * G idxZ x) =
                  (cLO * G idxZ x + aLO x) * (cRO * G idxZ x + aRO x)) + hanc
              rw [heq]
              refine Submodule.mem_sup_left ((B3 ⊔ _).add_mem (Submodule.mem_sup_left ?_)
                (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))
              refine B3.add_mem (Submodule.mem_sup_left ?_)
                (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))
              exact (B1 ⊔ _).add_mem (Submodule.mem_sup_left (B1.smul_mem cA hGZ_B1))
                (Submodule.mem_sup_left (hB1.1 haA))
            have hGT_sup : G idxT ∈
                B3 ⊔ Submodule.span F ({hA} : Set (Bfn n)) ⊔
                  Submodule.span F ({hB_fn} : Set (Bfn n)) := by
              have heq : G idxT = (cB • G idxZ + aB + wedgeFn uB vB) + hB_fn := funext fun x => by
                rw [hG idxT]; dsimp only
                rw [hLT_eq x, hRT_eq x, hg0.1, hg0.2]
                simp only [zero_mul, add_zero, hpLB_eq x, hpRB_eq x]
                have hanc := hGT_anc x
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                linear_combination (by ring : (aLT x + cLT * G idxZ x) * (aRT x + cRT * G idxZ x) =
                  (cLT * G idxZ x + aLT x) * (cRT * G idxZ x + aRT x)) + hanc
              rw [heq]
              refine ((B3 ⊔ _) ⊔ _).add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))
                (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
              refine B3.add_mem (Submodule.mem_sup_left ?_)
                (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
              exact (B1 ⊔ _).add_mem (Submodule.mem_sup_left (B1.smul_mem cB hGZ_B1))
                (Submodule.mem_sup_left (hB1.1 haB))
            have hPref3 : prefSub G 3 ≤
                B3 ⊔ Submodule.span F ({hA} : Set (Bfn n)) ⊔
                  Submodule.span F ({hB_fn} : Set (Bfn n)) := by
              rw [prefSub_succ G idxT, prefSub_succ G idxO]
              refine sup_le (sup_le ?_ ?_) ?_
              · exact le_trans hPref1_B1 (le_trans hB1_le_B3 (le_trans le_sup_left le_sup_left))
              · rw [Submodule.span_singleton_le_iff_mem]; exact hGO_sup
              · rw [Submodule.span_singleton_le_iff_mem]; exact hGT_sup
            obtain ⟨B4, hB3_le, hB4, hWit3, hPref4⟩ :=
              extend_budget_two_high_error hG hLR hB3 E hE_wt hE_zero idxTh hQC3 hPref3
            obtain ⟨B5, hB4_le, hB5, hWit4, _⟩ :=
              extend_budget_two_high_error hG hLR hB4 E hE_wt hE_zero idxFo hQC4 hPref4
            refine ⟨B5, hB5, prefSub_inter_quadSub_le G B5 hB5.1 fun k hk => ?_⟩
            fin_cases k
            · exact hB4_le (hB3_le (hB1_le_B3 (hPref1_B1 (quadWitness_mem_prefSub hk))))
            · exact absurd hk (by rw [show (⟨1, _⟩ : Fin 5) = kFirst from Fin.ext hkf1.symm]; exact hkFirst_not)
            · exact absurd hk hQC2
            · exact hB4_le hWit3
            · exact hWit4
          · -- Coupled subcase: Gate 2 reads Gate 1 (`gL ≠ 0 ∨ gR ≠ 0`)
            have hcoupled : gL ≠ 0 ∨ gR ≠ 0 := by
              by_contra hno; push Not at hno; exact hg0 hno
            have hLO_B1 : L idxO ∈ B1 := hPref1_B1 (hLR idxO).1
            have hRO_B1 : R idxO ∈ B1 := hPref1_B1 (hLR idxO).2
            have hGT_eq : ∀ x, G idxT x = (pLB x + gL * G idxO x) * (pRB x + gR * G idxO x) := by
              intro x; rw [hG idxT]; dsimp only; rw [hLT_eq x, hRT_eq x]
            have hPref3_sup : prefSub G 3 ≤
                B1 ⊔ Submodule.span F ({G idxO} : Set (Bfn n)) ⊔
                  Submodule.span F ({G idxT} : Set (Bfn n)) := by
              rw [prefSub_succ G idxT]
              exact sup_le_sup_right hPref2_GO _
            obtain ⟨B3, hB1_le, hB3, hWit3, hPref4_sup⟩ :=
              extend_budget_coupled_step hG hLR hB1 hLO_B1 hRO_B1 hpLB hpRB hcoupled hGT_eq
                hQC3 hPref3_sup
            obtain ⟨B5, hB3_le, hB5, hWit4, _⟩ :=
              extend_budget_coupled_step hG hLR hB3 (hB1_le hLO_B1) (hB1_le hRO_B1)
                (hB1_le hpLB) (hB1_le hpRB) hcoupled hGT_eq hQC4 hPref4_sup
            refine ⟨B5, hB5, prefSub_inter_quadSub_le G B5 hB5.1 fun k hk => ?_⟩
            fin_cases k
            · exact hB3_le (hB1_le (hPref1_B1 (quadWitness_mem_prefSub hk)))
            · exact absurd hk (by rw [show (⟨1, _⟩ : Fin 5) = kFirst from Fin.ext hkf1.symm]; exact hkFirst_not)
            · exact absurd hk hQC2
            · exact hB3_le hWit3
            · exact hWit4

/-! ### Circuit pruning, wedge realization, and five-gate optimality -/

theorem mem_span_range_exists_sum {n m : ℕ} (w : Fin m → Bfn n) {g : Bfn n}
    (hg : g ∈ Submodule.span F (Set.range w)) :
    ∃ c : Fin m → F, g = ∑ k : Fin m, c k • w k := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨k, rfl⟩
    refine ⟨Pi.single k 1, ?_⟩
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Pi.single_eq_of_ne hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  · exact ⟨0, by simp⟩
  · rintro fA fB _ _ ⟨cA, rfl⟩ ⟨cB, rfl⟩
    refine ⟨cA + cB, ?_⟩
    simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · rintro a fA _ ⟨cA, rfl⟩
    refine ⟨a • cA, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem evalBelow_mem_prefSub {n g : ℕ} (G : Fin g → Bfn n) (A : Affine (Fin n) g)
    (b : ℕ) :
    (fun x => A.evalBelow x b (fun j _ => G j x)) ∈ prefSub G b := by
  have heq : (fun x => A.evalBelow x b (fun j _ => G j x)) =
      (fun x => A.const + linForm A.lin x) +
        ∑ j : Fin g, (if j.val < b then A.gat j else 0) • G j := by
    funext x
    simp only [Affine.evalBelow, linForm, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [heq]
  refine (prefSub G b).add_mem
    (Submodule.mem_sup_left (isAffineFn_const_add_linForm A.const A.lin)) ?_
  refine (prefSub G b).sum_mem fun j _ => ?_
  by_cases hj : j.val < b
  · simp only [hj, ↓reduceIte]
    exact (prefSub G b).smul_mem (A.gat j)
      (Submodule.mem_sup_right (Submodule.subset_span ⟨j, hj, rfl⟩))
  · simp [hj]

def circuitGates {n : ℕ} {O : Type} (C : Circuit (Fin n) O) (r : Fin C.size) : Bfn n :=
  fun x => C.gateVal x r

def circuitLeft {n : ℕ} {O : Type} (C : Circuit (Fin n) O) (r : Fin C.size) : Bfn n :=
  fun x => (C.left r).evalBelow x r.val (fun j _ => C.gateVal x j)

def circuitRight {n : ℕ} {O : Type} (C : Circuit (Fin n) O) (r : Fin C.size) : Bfn n :=
  fun x => (C.right r).evalBelow x r.val (fun j _ => C.gateVal x j)

theorem circuitGates_eq_mul {n : ℕ} {O : Type} (C : Circuit (Fin n) O) (r : Fin C.size) :
    circuitGates C r = fun x => circuitLeft C r x * circuitRight C r x := by
  funext x
  rw [circuitGates, Circuit.gateVal]
  rfl

theorem circuitLeftRight_mem_prefSub {n : ℕ} {O : Type} (C : Circuit (Fin n) O)
    (r : Fin C.size) :
    circuitLeft C r ∈ prefSub (circuitGates C) r.val ∧
      circuitRight C r ∈ prefSub (circuitGates C) r.val :=
  ⟨evalBelow_mem_prefSub (circuitGates C) (C.left r) r.val,
    evalBelow_mem_prefSub (circuitGates C) (C.right r) r.val⟩

theorem circuitOut_mem_prefSub {n : ℕ} {O : Type} (C : Circuit (Fin n) O) (o : O) :
    (fun x => C.outVal x o) ∈ prefSub (circuitGates C) C.size :=
  evalBelow_mem_prefSub (circuitGates C) (C.out o) C.size

theorem isQuadFn_of_qmcLe {n : ℕ} {O : Type} {f : (Fin n → F) → O → F} {t : ℕ}
    (hq : QMCLe f t) (o : O) : IsQuadFn (fun x => f x o) := by
  obtain ⟨C, hCquad, _, hcomp⟩ := hq
  have hgate_quad : ∀ r : Fin C.size, (fun x => C.gateVal x r) ∈ quadSub n := by
    intro r
    have hL : (fun x => (C.left r).evalBelow x r.val (fun j _ => C.gateVal x j)) =
        fun x => (C.left r).const + linForm (C.left r).lin x := by
      funext x
      simp [Affine.evalBelow, linForm, (hCquad r _).1]
    have hR : (fun x => (C.right r).evalBelow x r.val (fun j _ => C.gateVal x j)) =
        fun x => (C.right r).const + linForm (C.right r).lin x := by
      funext x
      simp [Affine.evalBelow, linForm, (hCquad r _).2]
    have hG : (fun x => C.gateVal x r) =
        fun x => ((C.left r).const + linForm (C.left r).lin x) *
          ((C.right r).const + linForm (C.right r).lin x) := by
      funext x
      rw [Circuit.gateVal]
      exact congrArg₂ (· * ·) (congrFun hL x) (congrFun hR x)
    rw [hG]
    exact (isQuadFn_mul_affine
      (isAffineFn_const_add_linForm (C.left r).const (C.left r).lin)
      (isAffineFn_const_add_linForm (C.right r).const (C.right r).lin)).1
  have hout : (fun x => f x o) =
      (fun x => (C.out o).const + linForm (C.out o).lin x) +
        ∑ j : Fin C.size, (C.out o).gat j • (fun x => C.gateVal x j) := by
    funext x
    rw [← hcomp x o, Circuit.outVal]
    simp only [Affine.evalBelow, linForm, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Fin.is_lt, ↓reduceDIte]
  change (fun x => f x o) ∈ quadSub n
  rw [hout]
  refine (quadSub n).add_mem
    (affSub_le_quadSub n (isAffineFn_const_add_linForm (C.out o).const (C.out o).lin)) ?_
  exact (quadSub n).sum_mem fun j _ => (quadSub n).smul_mem ((C.out o).gat j) (hgate_quad j)

theorem qmcLe_of_hasWedgeBudget {n : ℕ} {O : Type} {f : (Fin n → F) → O → F}
    {B : Submodule F (Bfn n)} {t : ℕ} (hB : HasWedgeBudget B t)
    (hf : ∀ o : O, (fun x => f x o) ∈ B) : QMCLe f t := by
  classical
  rcases hB with ⟨_, _, u, v, hBle⟩
  have hdecomp : ∀ o : O, ∃ (c : F) (l : Fin n → F) (g : Fin t → F),
      ∀ x : Fin n → F, f x o = c + linForm l x + ∑ k : Fin t, g k * wedgeFn (u k) (v k) x := by
    intro o
    have hmem : (fun x => f x o) ∈
        affSub n ⊔ Submodule.span F (Set.range (fun k => wedgeFn (u k) (v k))) :=
      hBle (hf o)
    rw [Submodule.mem_sup] at hmem
    obtain ⟨aFn, haFn, qFn, hqFn, haq⟩ := hmem
    obtain ⟨c, l, ha_eq⟩ := (isAffineFn_iff_exists aFn).mp haFn
    obtain ⟨g, hq_eq⟩ := mem_span_range_exists_sum (fun k => wedgeFn (u k) (v k)) hqFn
    refine ⟨c, l, g, fun x => ?_⟩
    have hx := (congrFun haq x).symm
    rw [hx, Pi.add_apply, ha_eq x, hq_eq]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let cOut : O → F := fun o => Classical.choose (hdecomp o)
  let lOut : O → Fin n → F := fun o => Classical.choose (Classical.choose_spec (hdecomp o))
  let gOut : O → Fin t → F := fun o =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hdecomp o)))
  have hOutSpec : ∀ (o : O) (x : Fin n → F),
      f x o = cOut o + linForm (lOut o) x + ∑ k : Fin t, gOut o k * wedgeFn (u k) (v k) x :=
    fun o => Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hdecomp o)))
  let C : Circuit (Fin n) O :=
    { size := t
      left := fun k => ⟨0, u k, 0⟩
      right := fun k => ⟨0, v k, 0⟩
      out := fun o => ⟨cOut o, lOut o, gOut o⟩ }
  have hCquad : C.IsQuadratic := fun _ _ => ⟨rfl, rfl⟩
  have hGate : ∀ (x : Fin n → F) (k : Fin t), C.gateVal x k = wedgeFn (u k) (v k) x := by
    intro x k
    rw [Circuit.gateVal]
    change (Affine.evalBelow ⟨0, u k, 0⟩ x k.val _) * (Affine.evalBelow ⟨0, v k, 0⟩ x k.val _) = _
    simp [Affine.evalBelow, wedgeFn, linForm]
  refine ⟨C, hCquad, le_rfl, fun x o => ?_⟩
  rw [Circuit.outVal, hOutSpec o x]
  change Affine.evalBelow ⟨cOut o, lOut o, gOut o⟩ x t (fun j _ => C.gateVal x j) = _
  simp [Affine.evalBelow, linForm, hGate x, Fin.is_lt]

def substAffine {n s : ℕ} (rMax : Fin (s + 1)) (c : Fin (s + 1) → F)
    (cZero : F) (uZero : Fin n → F) (A : Affine (Fin n) (s + 1)) (useElim : Bool) :
    Affine (Fin n) s :=
  let aElim : F := if useElim then A.gat rMax else 0
  { const := A.const + aElim * cZero
    lin := fun i => A.lin i + aElim * uZero i
    gat := fun j =>
      A.gat (rMax.succAbove j) +
        if j.val < rMax.val then aElim * c (rMax.succAbove j) else 0 }

private theorem substAffine_evalBelow {n s : ℕ} (rMax : Fin (s + 1)) (c : Fin (s + 1) → F)
    (cZero : F) (uZero : Fin n → F) (A : Affine (Fin n) (s + 1))
    (x : Fin n → F) (origBound newBound : ℕ)
    (vOrig : Fin (s + 1) → F) (vNew : Fin s → F)
    (hBoundIff : ∀ j : Fin s, (rMax.succAbove j).val < origBound ↔ j.val < newBound)
    (hElimLe : rMax.val < origBound → rMax.val ≤ newBound)
    (hAgree : ∀ j : Fin s, j.val < newBound → vNew j = vOrig (rMax.succAbove j))
    (hElimVal : rMax.val < origBound →
      vOrig rMax = cZero + linForm uZero x +
        ∑ j : Fin s, if j.val < rMax.val then c (rMax.succAbove j) * vNew j else 0) :
    (substAffine rMax c cZero uZero A (decide (rMax.val < origBound))).evalBelow
        x newBound (fun j _ => vNew j) =
      A.evalBelow x origBound (fun j _ => vOrig j) := by
  let aElim : F := if rMax.val < origBound then A.gat rMax else 0
  have haElim_eq : (if decide (rMax.val < origBound) = true then A.gat rMax else 0) = aElim := by
    simp [aElim]
  unfold Affine.evalBelow substAffine
  dsimp only
  rw [haElim_eq]
  have hlin : ∑ i : Fin n, (A.lin i + aElim * uZero i) * x i =
      (∑ i : Fin n, A.lin i * x i) + aElim * linForm uZero x := by
    simp only [linForm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hgat_new :
      (∑ j : Fin s, if h : j.val < newBound then
          (A.gat (rMax.succAbove j) +
            if j.val < rMax.val then aElim * c (rMax.succAbove j) else 0) * vNew j
        else 0) =
      (∑ j : Fin s, if (rMax.succAbove j).val < origBound then
          A.gat (rMax.succAbove j) * vOrig (rMax.succAbove j)
        else 0) +
      aElim * (∑ j : Fin s, if j.val < rMax.val then c (rMax.succAbove j) * vNew j else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjNew : j.val < newBound
    · have hjOrig : (rMax.succAbove j).val < origBound := (hBoundIff j).mpr hjNew
      simp only [hjNew, ↓reduceDIte, hjOrig, ↓reduceIte, hAgree j hjNew]
      by_cases hjMax : j.val < rMax.val
      · simp only [hjMax, ↓reduceIte]; ring
      · simp only [hjMax, ↓reduceIte, add_zero, mul_zero]
    · have hjOrig : ¬ (rMax.succAbove j).val < origBound := fun h => hjNew ((hBoundIff j).mp h)
      simp only [hjNew, ↓reduceDIte, hjOrig, ↓reduceIte, zero_add]
      by_cases hjMax : j.val < rMax.val
      · have hnot : ¬ rMax.val < origBound := fun h =>
          hjNew (lt_of_lt_of_le hjMax (hElimLe h))
        have haZ : aElim = 0 := by simp [aElim, hnot]
        simp [hjMax, haZ]
      · simp [hjMax]
  have hgat_orig :
      (∑ j : Fin (s + 1), if h : j.val < origBound then A.gat j * vOrig j else 0) =
      (if rMax.val < origBound then A.gat rMax * vOrig rMax else 0) +
      (∑ j : Fin s, if (rMax.succAbove j).val < origBound then
          A.gat (rMax.succAbove j) * vOrig (rMax.succAbove j)
        else 0) := by
    have hconv : (∑ j : Fin (s + 1), if h : j.val < origBound then A.gat j * vOrig j else 0) =
        ∑ j : Fin (s + 1), if j.val < origBound then A.gat j * vOrig j else 0 := by
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
    rw [hconv, Fin.sum_univ_succAbove _ rMax]
  rw [hlin, hgat_new, hgat_orig]
  by_cases hlt : rMax.val < origBound
  · have haE : aElim = A.gat rMax := by simp [aElim, hlt]
    simp only [hlt, ↓reduceIte, haE, hElimVal hlt]
    ring
  · have haE : aElim = 0 := by simp [aElim, hlt]
    simp only [hlt, ↓reduceIte, haE]
    ring

private theorem succAbove_lt_orig {s : ℕ} (rMax : Fin (s + 1)) (r j : Fin s) :
    (rMax.succAbove j).val < (rMax.succAbove r).val ↔ j.val < r.val :=
  (Fin.strictMono_succAbove rMax).lt_iff_lt

private theorem le_of_lt_succAbove {s : ℕ} (rMax : Fin (s + 1)) (r : Fin s)
    (h : rMax.val < (rMax.succAbove r).val) : rMax.val ≤ r.val := by
  by_contra hnot
  have hrlt : r.castSucc < rMax := lt_of_not_ge hnot
  rw [Fin.succAbove_of_castSucc_lt rMax r hrlt] at h
  exact Nat.lt_asymm h hrlt

private theorem exists_nonredundant_circuit_aux {n : ℕ} {O : Type}
    (f : (Fin n → F) → O → F) :
    ∀ (m : ℕ) (C : Circuit (Fin n) O), C.size ≤ m → Computes C f →
      ∃ C' : Circuit (Fin n) O,
        C'.size ≤ C.size ∧ Computes C' f ∧
          ∀ c : Fin C'.size → F,
            IsAffineFn (fun x => ∑ r, c r * C'.gateVal x r) → ∀ r, c r = 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro C hC hcomp
    refine ⟨C, le_rfl, hcomp, fun c _ r => ?_⟩
    have := r.isLt
    omega
  | succ m ih =>
    intro C hC hcomp
    by_cases hrel : ∃ (c : Fin C.size → F) (r : Fin C.size),
        c r ≠ 0 ∧ IsAffineFn (fun x => ∑ j, c j * C.gateVal x j)
    · rcases C with ⟨sz, leftF, rightF, outF⟩
      rcases sz with _ | s
      · obtain ⟨_, r, _, _⟩ := hrel
        exact Fin.elim0 r
      · let COrig : Circuit (Fin n) O := ⟨s + 1, leftF, rightF, outF⟩
        change COrig.size ≤ m + 1 at hC
        change Computes COrig f at hcomp
        obtain ⟨c, rWit, hrWit, hAff⟩ := hrel
        change ∃ C' : Circuit (Fin n) O,
          C'.size ≤ COrig.size ∧ Computes C' f ∧
            ∀ c' : Fin C'.size → F,
              IsAffineFn (fun x => ∑ r, c' r * C'.gateVal x r) → ∀ r, c' r = 0
        let nzSet : Finset (Fin (s + 1)) := Finset.univ.filter (fun j => c j ≠ 0)
        have hnz_ne : nzSet.Nonempty := ⟨rWit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrWit⟩⟩
        let rMax : Fin (s + 1) := nzSet.max' hnz_ne
        have hrMax_nz : c rMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nzSet hnz_ne)).2
        have hrMax_one : c rMax = 1 := by
          rcases f_zero_or_one (c rMax) with h0 | h1
          · exact absurd h0 hrMax_nz
          · exact h1
        have hAfterZero : ∀ j : Fin (s + 1), rMax.val < j.val → c j = 0 := by
          intro j hj
          by_contra hcj
          have hmem : j ∈ nzSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩
          exact not_lt_of_ge (Finset.le_max' nzSet j hmem) hj
        obtain ⟨cZero, uZero, hAffEq⟩ :=
          (isAffineFn_iff_exists (fun x => ∑ j : Fin (s + 1), c j * COrig.gateVal x j)).mp hAff
        have hMaxExpr : ∀ x : Fin n → F,
            COrig.gateVal x rMax = cZero + linForm uZero x +
              ∑ j : Fin s,
                if j.val < rMax.val then c (rMax.succAbove j) * COrig.gateVal x (rMax.succAbove j)
                else 0 := by
          intro x
          have hsum := hAffEq x
          rw [Fin.sum_univ_succAbove _ rMax, hrMax_one, one_mul] at hsum
          have htail :
              (∑ j : Fin s, c (rMax.succAbove j) * COrig.gateVal x (rMax.succAbove j)) =
              ∑ j : Fin s,
                if j.val < rMax.val then c (rMax.succAbove j) * COrig.gateVal x (rMax.succAbove j)
                else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j.val < rMax.val
            · simp [hj]
            · have hge : rMax ≤ j.castSucc := le_of_not_gt hj
              have hgt : rMax.val < (rMax.succAbove j).val := by
                rw [Fin.succAbove_of_le_castSucc rMax j hge]
                exact Nat.lt_succ_of_le hge
              simp [hj, hAfterZero (rMax.succAbove j) hgt]
          rw [htail] at hsum
          have hmove : COrig.gateVal x rMax +
              ((∑ j : Fin s,
                if j.val < rMax.val then c (rMax.succAbove j) * COrig.gateVal x (rMax.succAbove j)
                else 0) +
              (cZero + linForm uZero x)) = 0 := by
            rw [← add_assoc, hsum, f_add_self]
          have heq := f_eq_of_add_zero _ _ hmove
          rw [heq, add_comm]
        let CNew : Circuit (Fin n) O :=
          { size := s
            left := fun r =>
              substAffine rMax c cZero uZero (COrig.left (rMax.succAbove r))
                (decide (rMax.val < (rMax.succAbove r).val))
            right := fun r =>
              substAffine rMax c cZero uZero (COrig.right (rMax.succAbove r))
                (decide (rMax.val < (rMax.succAbove r).val))
            out := fun o =>
              substAffine rMax c cZero uZero (COrig.out o) (decide (rMax.val < s + 1)) }
        have hGateEq : ∀ (x : Fin n → F) (k : ℕ),
            ∀ r : Fin s, r.val < k → CNew.gateVal x r = COrig.gateVal x (rMax.succAbove r) := by
          intro x k
          induction k with
          | zero => intro r hr; omega
          | succ k ihk =>
            intro r hr
            by_cases hrk : r.val < k
            · exact ihk r hrk
            · have hreq : r.val = k := by omega
              have hAgreeR : ∀ j : Fin s, j.val < r.val →
                  CNew.gateVal x j = COrig.gateVal x (rMax.succAbove j) :=
                fun j hj => ihk j (by omega)
              have hElimR : rMax.val < (rMax.succAbove r).val →
                  COrig.gateVal x rMax = cZero + linForm uZero x +
                    ∑ j : Fin s,
                      if j.val < rMax.val then c (rMax.succAbove j) * CNew.gateVal x j else 0 := by
                intro hlt
                have hle : rMax.val ≤ r.val := le_of_lt_succAbove rMax r hlt
                rw [hMaxExpr x]
                congr 1
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases hj : j.val < rMax.val
                · simp [hj, hAgreeR j (lt_of_lt_of_le hj hle)]
                · simp [hj]
              have hL := substAffine_evalBelow rMax c cZero uZero
                (COrig.left (rMax.succAbove r)) x (rMax.succAbove r).val r.val
                (COrig.gateVal x) (CNew.gateVal x) (succAbove_lt_orig rMax r)
                (le_of_lt_succAbove rMax r) hAgreeR hElimR
              have hR := substAffine_evalBelow rMax c cZero uZero
                (COrig.right (rMax.succAbove r)) x (rMax.succAbove r).val r.val
                (COrig.gateVal x) (CNew.gateVal x) (succAbove_lt_orig rMax r)
                (le_of_lt_succAbove rMax r) hAgreeR hElimR
              rw [Circuit.gateVal, Circuit.gateVal]
              exact congrArg₂ (· * ·) hL hR
        have hAllGates : ∀ (x : Fin n → F) (r : Fin s),
            CNew.gateVal x r = COrig.gateVal x (rMax.succAbove r) :=
          fun x r => hGateEq x s r r.isLt
        have hNewComp : Computes CNew f := by
          intro x o
          rw [← hcomp x o, Circuit.outVal, Circuit.outVal]
          refine substAffine_evalBelow rMax c cZero uZero (COrig.out o) x (s + 1) s
            (COrig.gateVal x) (CNew.gateVal x)
            (fun j => ⟨fun _ => j.isLt, fun _ => (rMax.succAbove j).isLt⟩)
            (fun _ => Nat.le_of_lt_succ rMax.isLt)
            (fun j _ => hAllGates x j) (fun _ => ?_)
          rw [hMaxExpr x]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.val < rMax.val
          · simp [hj, hAllGates x j]
          · simp [hj]
        have hNewSize : CNew.size ≤ m := by
          change s ≤ m
          change s + 1 ≤ m + 1 at hC
          omega
        obtain ⟨C', hC'_le, hC'_comp, hC'_nr⟩ := ih CNew hNewSize hNewComp
        exact ⟨C', le_trans hC'_le (Nat.le_succ s), hC'_comp, hC'_nr⟩
    · refine ⟨C, le_rfl, hcomp, fun c hc r => ?_⟩
      by_contra hcr
      exact hrel ⟨c, r, hcr, hc⟩

theorem exists_nonredundant_circuit {n : ℕ} {O : Type} (f : (Fin n → F) → O → F)
    (C : Circuit (Fin n) O) (hcomp : Computes C f) :
    ∃ C' : Circuit (Fin n) O,
      C'.size ≤ C.size ∧ Computes C' f ∧
        ∀ c : Fin C'.size → F,
          IsAffineFn (fun x => ∑ r, c r * C'.gateVal x r) → ∀ r, c r = 0 :=
  exists_nonredundant_circuit_aux f C.size C le_rfl hcomp

/-- Over `𝔽₂` on arbitrary numbers of inputs and outputs, every map with quadratic coordinate
functions and multiplicative complexity `t ≤ 5` has quadratic multiplicative complexity at most
`t`. -/
theorem qmcLe_of_mcLe_le_five {n : ℕ} {O : Type} {f : (Fin n → F) → O → F} {t : ℕ}
    (hquad : ∀ o : O, IsQuadFn (fun x => f x o)) (ht : t ≤ 5) (hmc : MCLe f t) :
    QMCLe f t := by
  obtain ⟨C, hC_le, hC_comp⟩ := hmc
  obtain ⟨C', hC'_le, hC'_comp, hC'_nr⟩ := exists_nonredundant_circuit f C hC_comp
  have hsz : C'.size ≤ 5 := le_trans hC'_le (le_trans hC_le ht)
  obtain ⟨B, hB, hSub⟩ := prefSub_five_gate_budget hsz
    (circuitGates C') (circuitLeft C') (circuitRight C')
    (circuitGates_eq_mul C') (circuitLeftRight_mem_prefSub C') hC'_nr
  refine qmcLe_of_hasWedgeBudget (hasWedgeBudget_mono hB (le_trans hC'_le hC_le)) fun o => ?_
  refine hSub ⟨?_, hquad o⟩
  have hout : (fun x => f x o) = fun x => C'.outVal x o := funext fun x => (hC'_comp x o).symm
  rw [hout]
  exact circuitOut_mem_prefSub C' o

/-- On six inputs, every quadratic map computed by an XOR–AND circuit with `t ≤ 5` AND gates has a
quadratic circuit with at most `t` AND gates. This settles `NoSeparationUpToFiveGatesOnSixInputs`. -/
theorem noSeparationUpToFiveGatesOnSixInputs : NoSeparationUpToFiveGatesOnSixInputs := by
  intro k f ⟨tQ, htQ⟩ t ht hmc
  exact qmcLe_of_mcLe_le_five (isQuadFn_of_qmcLe htQ) ht hmc

/-- No map separates multiplicative complexity from quadratic multiplicative complexity with at most
five AND gates. This settles `¬ SeparationWithFiveGates`. -/
theorem not_separationWithFiveGates : ¬ SeparationWithFiveGates := by
  rintro ⟨n, k, f, ⟨tQ, htQ⟩, hmc, hnqmc⟩
  exact hnqmc (qmcLe_of_mcLe_le_five (isQuadFn_of_qmcLe htQ) le_rfl hmc)

end TruthMines.MultiplicativeComplexity
