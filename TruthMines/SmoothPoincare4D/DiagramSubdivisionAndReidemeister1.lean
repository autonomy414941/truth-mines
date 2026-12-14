/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.SmoothPoincare4D.DiagramConeAndGaussianElimination

/-!
# Pillar XXI (Part B): Reidemeister I, II & III Chain-Homotopy Invariance on Compiled Planar Link Diagrams

Building directly on the last-crossing cone factorization (`diagramSuccConeIso`) and universal
division-free mapping-cone Gaussian elimination (`outerCircleMergeCone_sdr`,
`outerCircleSplitCone_sdr`, `r2TwoSquareBigon_sdr`, `r3ThreeCubeBigon_sdr`,
`r3Reduced5SwapIso`) in `DiagramConeAndGaussianElimination.lean`, this module proves two-sided
`R`-linear **chain-homotopy equivalences (`NatChainHomotopyEquiv`) under Reidemeister moves I, II,
and III directly on the general `n`-crossing planar link diagram-to-hypercube compiler
(`CheckerboardLinkDiagram.toNatCochainComplex R h t`)** over *every* commutative ring `R` and
arbitrary deformed Bar-Natan Frobenius parameters `h, t : R`.
-/

namespace TruthMines.SmoothPoincare4D

noncomputable section

universe u v

/-! ## Section 1: Finite-Support Swap-Word Engine & `liftFinPerm` / `subdividePerm` Cycle Theory -/

section LiftAndSubdivideCycleTheory

/-- Evaluate a list of transposition pairs `(i, j)` in `Equiv.Perm (Fin r)`. -/
def evalSwapWord {r : ℕ} (l : List (Fin r × Fin r)) : Equiv.Perm (Fin r) :=
  (l.map (fun p => Equiv.swap p.1 p.2)).prod

/-- Evaluate a list of `Fin r` transposition pairs inside `Equiv.Perm α` along `S : Fin r → α`. -/
def evalSwapWordIn {r : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin r → α) (l : List (Fin r × Fin r)) : Equiv.Perm α :=
  (l.map (fun p => Equiv.swap (S p.1) (S p.2))).prod

theorem evalSwapWordIn_apply_image {r : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin r → α) (hS : Function.Injective S) :
    ∀ (l : List (Fin r × Fin r)) (i : Fin r),
      evalSwapWordIn S l (S i) = S (evalSwapWord l i)
  | [], _ => rfl
  | (p, q) :: tl, i => by
      change Equiv.swap (S p) (S q) (evalSwapWordIn S tl (S i)) =
        S (Equiv.swap p q (evalSwapWord tl i))
      rw [evalSwapWordIn_apply_image S hS tl i]
      set j := evalSwapWord tl i
      by_cases hjp : j = p
      · subst hjp; simp
      · by_cases hjq : j = q
        · subst hjq; simp
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hjp (hS h)) (fun h => hjq (hS h)),
              Equiv.swap_apply_of_ne_of_ne hjp hjq]

theorem evalSwapWordIn_apply_outside {r : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin r → α) (x : α) (hx : ∀ i : Fin r, x ≠ S i) :
    ∀ (l : List (Fin r × Fin r)), evalSwapWordIn S l x = x
  | [] => rfl
  | (p, q) :: tl => by
      change Equiv.swap (S p) (S q) (evalSwapWordIn S tl x) = x
      rw [evalSwapWordIn_apply_outside S x hx tl]
      exact Equiv.swap_apply_of_ne_of_ne (hx p) (hx q)

/-- Decidable finite-support swap-word equality criterion: any swap identity holding on `Fin r`
automatically holds along any injective `S : Fin r → α`. -/
theorem evalSwapWordIn_eq_of_evalSwapWord_eq {r : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin r → α) (hS : Function.Injective S)
    (l₁ l₂ : List (Fin r × Fin r))
    (heq : ∀ i : Fin r, evalSwapWord l₁ i = evalSwapWord l₂ i) :
    evalSwapWordIn S l₁ = evalSwapWordIn S l₂ := by
  ext x
  by_cases hx : ∃ i : Fin r, x = S i
  · rcases hx with ⟨i, rfl⟩
    rw [evalSwapWordIn_apply_image S hS l₁ i, evalSwapWordIn_apply_image S hS l₂ i, heq i]
  · have hx' : ∀ i : Fin r, x ≠ S i := fun i h => hx ⟨i, h⟩
    rw [evalSwapWordIn_apply_outside S x hx' l₁, evalSwapWordIn_apply_outside S x hx' l₂]

private theorem finset_min'_congr {α : Type*} [LinearOrder α]
    {s₁ s₂ : Finset α} (h : s₁ = s₂) (h1 : s₁.Nonempty) (h2 : s₂.Nonempty) :
    s₁.min' h1 = s₂.min' h2 := by
  subst h; rfl

theorem cycleMin_eq_of_permOrbit_eq {m : ℕ} {π₁ π₂ : Equiv.Perm (Fin m)} {x₁ x₂ : Fin m}
    (h : permOrbit π₁ x₁ = permOrbit π₂ x₂) :
    cycleMin π₁ x₁ = cycleMin π₂ x₂ :=
  finset_min'_congr h (permOrbit_nonempty π₁ x₁) (permOrbit_nonempty π₂ x₂)

theorem cycleMin_congr_perm {m : ℕ} {π₁ π₂ : Equiv.Perm (Fin m)}
    (hπ : π₁ = π₂) (x : Fin m) :
    cycleMin π₁ x = cycleMin π₂ x := by
  subst hπ; rfl

theorem cycleRepOf_congr_arg {m : ℕ} (π : Equiv.Perm (Fin m)) {x y : Fin m} (h : x = y) :
    cycleRepOf π x = cycleRepOf π y :=
  congrArg (cycleRepOf π) h

/-- Lift `π : Equiv.Perm (Fin m)` to `Equiv.Perm (Fin (m + 1))` fixing `Fin.last m`. -/
def liftFinPerm {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun x => (π x).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun x => (π.symm x).castSucc)
  left_inv x := by refine Fin.lastCases ?_ (fun y => ?_) x <;> simp
  right_inv x := by refine Fin.lastCases ?_ (fun y => ?_) x <;> simp

@[simp]
theorem liftFinPerm_castSucc {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m) :
    liftFinPerm π x.castSucc = (π x).castSucc := by
  unfold liftFinPerm; simp

@[simp]
theorem liftFinPerm_last {m : ℕ} (π : Equiv.Perm (Fin m)) :
    liftFinPerm π (Fin.last m) = Fin.last m := by
  unfold liftFinPerm; simp

@[simp]
theorem liftFinPerm_one (m : ℕ) : liftFinPerm (1 : Equiv.Perm (Fin m)) = 1 := by
  ext x; refine Fin.lastCases ?_ (fun y => ?_) x <;> simp

theorem liftFinPerm_mul {m : ℕ} (π₁ π₂ : Equiv.Perm (Fin m)) :
    liftFinPerm (π₁ * π₂) = liftFinPerm π₁ * liftFinPerm π₂ := by
  ext x; refine Fin.lastCases ?_ (fun y => ?_) x <;> simp

theorem liftFinPerm_list_prod {m : ℕ} :
    ∀ (l : List (Equiv.Perm (Fin m))),
      liftFinPerm l.prod = (l.map liftFinPerm).prod
  | [] => by simp
  | hd :: tl => by simp [liftFinPerm_mul, liftFinPerm_list_prod tl]

theorem liftFinPerm_swap {m : ℕ} (a b : Fin m) :
    liftFinPerm (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
  ext x
  refine Fin.lastCases ?_ (fun y => ?_) x
  · rw [liftFinPerm_last,
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm]
  · rw [liftFinPerm_castSucc]
    by_cases hya : y = a
    · subst hya; simp
    · by_cases hyb : y = b
      · subst hyb; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hya hyb,
            Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.not.mpr hya)
              (Fin.castSucc_inj.not.mpr hyb)]

theorem iterApply_liftFinPerm_castSucc {m : ℕ} (π : Equiv.Perm (Fin m)) :
    ∀ (k : ℕ) (x : Fin m),
      iterApply (liftFinPerm π) k x.castSucc = (iterApply π k x).castSucc
  | 0, _ => rfl
  | k + 1, x => by
      simp only [iterApply]
      rw [iterApply_liftFinPerm_castSucc π k x, liftFinPerm_castSucc]

theorem iterApply_liftFinPerm_last {m : ℕ} (π : Equiv.Perm (Fin m)) :
    ∀ k : ℕ, iterApply (liftFinPerm π) k (Fin.last m) = Fin.last m
  | 0 => rfl
  | k + 1 => by
      simp only [iterApply]
      rw [iterApply_liftFinPerm_last π k, liftFinPerm_last]

theorem permOrbit_liftFinPerm_castSucc {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m) :
    permOrbit (liftFinPerm π) x.castSucc = (permOrbit π x).map Fin.castSuccEmb := by
  ext z
  simp only [Finset.mem_map, Fin.castSuccEmb_apply]
  constructor
  · intro hz
    rw [mem_permOrbit_iff_exists_pow] at hz
    rcases hz with ⟨k, rfl⟩
    rw [← iterApply_eq_perm_pow, iterApply_liftFinPerm_castSucc]
    refine ⟨iterApply π k x, ?_, rfl⟩
    rw [iterApply_eq_perm_pow]
    exact (mem_permOrbit_iff_exists_pow π x ((π ^ k) x)).mpr ⟨k, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mem_permOrbit_iff_exists_pow] at hy
    rcases hy with ⟨k, rfl⟩
    rw [mem_permOrbit_iff_exists_pow]
    refine ⟨k, ?_⟩
    rw [← iterApply_eq_perm_pow, iterApply_liftFinPerm_castSucc, iterApply_eq_perm_pow]

theorem permOrbit_liftFinPerm_last {m : ℕ} (π : Equiv.Perm (Fin m)) :
    permOrbit (liftFinPerm π) (Fin.last m) = {Fin.last m} := by
  ext z
  simp only [Finset.mem_singleton]
  constructor
  · intro hz
    rw [mem_permOrbit_iff_exists_pow] at hz
    rcases hz with ⟨k, rfl⟩
    rw [← iterApply_eq_perm_pow, iterApply_liftFinPerm_last]
  · rintro rfl
    exact mem_permOrbit_self _ _

theorem cycleMin_liftFinPerm_castSucc {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m) :
    cycleMin (liftFinPerm π) x.castSucc = (cycleMin π x).castSucc := by
  refine le_antisymm ?_ ((Finset.le_min'_iff _ _).mpr ?_)
  · apply Finset.min'_le
    rw [permOrbit_liftFinPerm_castSucc, Finset.mem_map]
    exact ⟨cycleMin π x, cycleMin_mem_permOrbit π x, rfl⟩
  · intro z hz
    rw [permOrbit_liftFinPerm_castSucc, Finset.mem_map] at hz
    rcases hz with ⟨y, hy, rfl⟩
    exact Fin.castSucc_le_castSucc_iff.mpr (Finset.min'_le _ y hy)

theorem cycleMin_liftFinPerm_last {m : ℕ} (π : Equiv.Perm (Fin m)) :
    cycleMin (liftFinPerm π) (Fin.last m) = Fin.last m := by
  refine le_antisymm (Finset.min'_le _ _ (mem_permOrbit_self _ _))
    ((Finset.le_min'_iff _ _).mpr ?_)
  intro z hz
  rw [permOrbit_liftFinPerm_last, Finset.mem_singleton] at hz
  rw [hz]

/-- Subdivide dart `d₀ : Fin m` of `π : Equiv.Perm (Fin m)` by inserting `Fin.last m` immediately
after `d₀.castSucc` in its cycle. -/
def subdividePerm {m : ℕ} (π : Equiv.Perm (Fin m)) (d₀ : Fin m) :
    Equiv.Perm (Fin (m + 1)) :=
  liftFinPerm π * Equiv.swap d₀.castSucc (Fin.last m)

theorem subdividePerm_apply_d0 {m : ℕ} (π : Equiv.Perm (Fin m)) (d₀ : Fin m) :
    subdividePerm π d₀ d₀.castSucc = Fin.last m := by
  simp [subdividePerm]

theorem last_not_mem_permOrbit_liftFinPerm_castSucc {m : ℕ}
    (π : Equiv.Perm (Fin m)) (x : Fin m) :
    Fin.last m ∉ permOrbit (liftFinPerm π) x.castSucc := by
  rw [permOrbit_liftFinPerm_castSucc, Finset.mem_map]
  rintro ⟨y, _, hy⟩
  exact Fin.castSucc_ne_last y hy

theorem cycleMin_subdividePerm_castSucc {m : ℕ} (π : Equiv.Perm (Fin m)) (d₀ x : Fin m) :
    cycleMin (subdividePerm π d₀) x.castSucc = (cycleMin π x).castSucc := by
  unfold subdividePerm
  have hmerge := permOrbit_mul_swap_merge (liftFinPerm π) d₀.castSucc (Fin.last m)
    (last_not_mem_permOrbit_liftFinPerm_castSucc π d₀)
  by_cases hx : x ∈ permOrbit π d₀
  · have hx_lift : x.castSucc ∈ permOrbit (liftFinPerm π) d₀.castSucc := by
      rw [permOrbit_liftFinPerm_castSucc, Finset.mem_map]
      exact ⟨x, hx, rfl⟩
    have horb_x_d0 : permOrbit π x = permOrbit π d₀ := permOrbit_eq_of_mem hx
    have hmin_x_d0 : cycleMin π x = cycleMin π d₀ :=
      cycleMin_eq_of_permOrbit_eq horb_x_d0
    have hx_sub : x.castSucc ∈ permOrbit
        (liftFinPerm π * Equiv.swap d₀.castSucc (Fin.last m)) d₀.castSucc := by
      rw [hmerge.1]
      exact Finset.mem_union_left _ hx_lift
    have horb_sub : permOrbit (liftFinPerm π * Equiv.swap d₀.castSucc (Fin.last m)) x.castSucc =
        permOrbit (liftFinPerm π) d₀.castSucc ∪ {Fin.last m} := by
      rw [permOrbit_eq_of_mem hx_sub, hmerge.1, permOrbit_liftFinPerm_last]
    rw [hmin_x_d0]
    refine le_antisymm ?_ ((Finset.le_min'_iff _ _).mpr ?_)
    · apply Finset.min'_le
      rw [horb_sub, Finset.mem_union, permOrbit_liftFinPerm_castSucc, Finset.mem_map]
      exact Or.inl ⟨cycleMin π d₀, cycleMin_mem_permOrbit π d₀, rfl⟩
    · intro z hz
      rw [horb_sub, Finset.mem_union, Finset.mem_singleton,
          permOrbit_liftFinPerm_castSucc, Finset.mem_map] at hz
      rcases hz with ⟨y, hy, rfl⟩ | rfl
      · exact Fin.castSucc_le_castSucc_iff.mpr (Finset.min'_le _ y hy)
      · exact le_of_lt (Fin.castSucc_lt_last _)
  · have hnot_d0 : d₀.castSucc ∉ permOrbit (liftFinPerm π) x.castSucc := by
      rw [permOrbit_liftFinPerm_castSucc, Finset.mem_map]
      rintro ⟨y, hy, hy_eq⟩
      have hyd : y = d₀ := Fin.castSucc_inj.mp hy_eq
      subst hyd
      exact hx (mem_permOrbit_symm hy)
    have hnot_last := last_not_mem_permOrbit_liftFinPerm_castSucc π x
    have horb := permOrbit_mul_swap_of_not_mem (liftFinPerm π) d₀.castSucc (Fin.last m)
      x.castSucc hnot_d0 hnot_last
    exact (cycleMin_eq_of_permOrbit_eq horb).trans (cycleMin_liftFinPerm_castSucc π x)

theorem cycleMin_subdividePerm_last {m : ℕ} (π : Equiv.Perm (Fin m)) (d₀ : Fin m) :
    cycleMin (subdividePerm π d₀) (Fin.last m) = (cycleMin π d₀).castSucc := by
  have hmem : Fin.last m ∈ permOrbit (subdividePerm π d₀) d₀.castSucc := by
    rw [mem_permOrbit_iff_exists_pow]
    exact ⟨1, by simp [pow_one, subdividePerm_apply_d0]⟩
  have hmin : cycleMin (subdividePerm π d₀) (Fin.last m) =
      cycleMin (subdividePerm π d₀) d₀.castSucc :=
    cycleMin_eq_of_permOrbit_eq (permOrbit_eq_of_mem hmem)
  rw [hmin, cycleMin_subdividePerm_castSucc]

theorem cycleRepOf_subdividePerm_castSucc_val {m : ℕ}
    (π : Equiv.Perm (Fin m)) (d₀ x : Fin m) :
    (cycleRepOf (subdividePerm π d₀) x.castSucc).1 = (cycleMin π x).castSucc :=
  cycleMin_subdividePerm_castSucc π d₀ x

theorem cycleRepOf_subdividePerm_last {m : ℕ} (π : Equiv.Perm (Fin m)) (d₀ : Fin m) :
    cycleRepOf (subdividePerm π d₀) (Fin.last m) =
      cycleRepOf (subdividePerm π d₀) d₀.castSucc := by
  apply Subtype.ext
  change cycleMin (subdividePerm π d₀) (Fin.last m) =
    cycleMin (subdividePerm π d₀) d₀.castSucc
  rw [cycleMin_subdividePerm_last, cycleMin_subdividePerm_castSucc]

end LiftAndSubdivideCycleTheory

/-! ## Section 2: Basepoint Frobenius Dart Action & `SameBaseCycles` / `SameBasePlusBigon` Intertwiners -/

section BasepointActionAndCycleIntertwiners

/-- Structure constants of left multiplication by `a : QuadExt R h t` (`a = a.re + a.im · X`) in the
`{false = 1, true = X}` basis of `A = R[X]/(X² - hX - t)`. -/
def frobeniusActCoeff {R : Type*} [CommRing R] (h t : R) (a : QuadExt R h t) :
    Bool → Bool → R
  | false, false => a.re
  | false, true  => a.im
  | true,  false => a.im * t
  | true,  true  => a.re + a.im * h

/-- `R`-linear action of `a : QuadExt R h t` on circle `c₀ : I` inside `MultiCircleState R I`. -/
def circleFrobeniusMul {R : Type*} [CommRing R] (h t : R)
    {I : Type*} [DecidableEq I] (c₀ : I) (a : QuadExt R h t) :
    MultiCircleState R I →ₗ[R] MultiCircleState R I where
  toFun f σ :=
    boolSum fun b => frobeniusActCoeff h t a b (σ c₀) * f (Function.update σ c₀ b)
  map_add' f g := by
    funext σ; dsimp only [Pi.add_apply, boolSum]; ring
  map_smul' r f := by
    funext σ; dsimp only [Pi.smul_apply, RingHom.id_apply, boolSum]; ring

@[simp]
theorem circleFrobeniusMul_apply {R : Type*} [CommRing R] (h t : R)
    {I : Type*} [DecidableEq I] (c₀ : I) (a : QuadExt R h t)
    (f : MultiCircleState R I) (σ : I → Bool) :
    circleFrobeniusMul h t c₀ a f σ =
      boolSum fun b => frobeniusActCoeff h t a b (σ c₀) * f (Function.update σ c₀ b) := rfl

private theorem update_liftMergeState_c1 {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c₁ c₂ : I₁) (σ₂ : I₂ → Bool) (b₁ b₂ b : Bool) :
    Function.update (liftMergeState fwd c₁ c₂ σ₂ b₁ b₂) c₁ b =
      liftMergeState fwd c₁ c₂ σ₂ b b₂ := by
  funext c
  by_cases hc : c = c₁
  · subst hc; simp [liftMergeState]
  · simp [liftMergeState, hc]

private theorem update_liftMergeState_c2 {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c₁ c₂ : I₁) (hne : c₁ ≠ c₂) (σ₂ : I₂ → Bool) (b₁ b₂ b : Bool) :
    Function.update (liftMergeState fwd c₁ c₂ σ₂ b₁ b₂) c₂ b =
      liftMergeState fwd c₁ c₂ σ₂ b₁ b := by
  funext c
  by_cases hc2 : c = c₂
  · subst hc2; simp [liftMergeState, hne.symm]
  · simp [liftMergeState, hc2]

private theorem liftMergeState_update_cout {I₁ I₂ : Type*} [DecidableEq I₁] [DecidableEq I₂]
    (fwd : I₁ → I₂) (c₁ c₂ : I₁) (c_out : I₂)
    (hspec : ∀ x : I₁, x ≠ c₁ → x ≠ c₂ → fwd x ≠ c_out)
    (σ₂ : I₂ → Bool) (b₁ b₂ b : Bool) :
    liftMergeState fwd c₁ c₂ (Function.update σ₂ c_out b) b₁ b₂ =
      liftMergeState fwd c₁ c₂ σ₂ b₁ b₂ := by
  funext c
  unfold liftMergeState
  by_cases hc1 : c = c₁
  · simp [hc1]
  · by_cases hc2 : c = c₂
    · simp [hc2]
    · simp [hc1, hc2, Function.update_of_ne (hspec c hc1 hc2)]

private theorem liftMergeState_update_spec {I₁ I₂ : Type*} [DecidableEq I₁] [DecidableEq I₂]
    (fwd : I₁ → I₂) (c₁ c₂ c₀ : I₁)
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂)
    (hinj : ∀ x : I₁, x ≠ c₁ → x ≠ c₂ → (fwd x = fwd c₀ ↔ x = c₀))
    (σ₂ : I₂ → Bool) (b₁ b₂ b : Bool) :
    liftMergeState fwd c₁ c₂ (Function.update σ₂ (fwd c₀) b) b₁ b₂ =
      Function.update (liftMergeState fwd c₁ c₂ σ₂ b₁ b₂) c₀ b := by
  funext c
  by_cases hc0 : c = c₀
  · subst hc0; simp [liftMergeState, hc01, hc02]
  · rw [Function.update_of_ne hc0]
    unfold liftMergeState
    by_cases hc1 : c = c₁
    · simp [hc1]
    · by_cases hc2 : c = c₂
      · simp [hc2]
      · have hne_fwd : fwd c ≠ fwd c₀ := fun h => hc0 ((hinj c hc1 hc2).mp h)
        simp [hc1, hc2, Function.update_of_ne hne_fwd]

private theorem update_liftSplitState_cin {I₁ I₂ : Type*} [DecidableEq I₁]
    (fwd : I₁ → I₂) (c_in : I₁) (σ₂ : I₂ → Bool) (b_in b : Bool) :
    Function.update (liftSplitState fwd c_in σ₂ b_in) c_in b =
      liftSplitState fwd c_in σ₂ b := by
  funext c
  by_cases hc : c = c_in
  · subst hc; simp [liftSplitState]
  · simp [liftSplitState, hc]

private theorem liftSplitState_update_out {I₁ I₂ : Type*} [DecidableEq I₁] [DecidableEq I₂]
    (fwd : I₁ → I₂) (c_in : I₁) (e : I₂)
    (hspec : ∀ x : I₁, x ≠ c_in → fwd x ≠ e)
    (σ₂ : I₂ → Bool) (b_in b : Bool) :
    liftSplitState fwd c_in (Function.update σ₂ e b) b_in =
      liftSplitState fwd c_in σ₂ b_in := by
  funext c
  unfold liftSplitState
  by_cases hc : c = c_in
  · simp [hc]
  · simp [hc, Function.update_of_ne (hspec c hc)]

private theorem liftSplitState_update_spec {I₁ I₂ : Type*} [DecidableEq I₁] [DecidableEq I₂]
    (fwd : I₁ → I₂) (c_in c₀ : I₁) (hc0 : c₀ ≠ c_in)
    (hinj : ∀ x : I₁, x ≠ c_in → (fwd x = fwd c₀ ↔ x = c₀))
    (σ₂ : I₂ → Bool) (b_in b : Bool) :
    liftSplitState fwd c_in (Function.update σ₂ (fwd c₀) b) b_in =
      Function.update (liftSplitState fwd c_in σ₂ b_in) c₀ b := by
  funext c
  by_cases hc : c = c₀
  · subst hc; simp [liftSplitState, hc0]
  · rw [Function.update_of_ne hc]
    unfold liftSplitState
    by_cases hcin : c = c_in
    · simp [hcin]
    · have hne_fwd : fwd c ≠ fwd c₀ := fun h => hc ((hinj c hcin).mp h)
      simp [hcin, Function.update_of_ne hne_fwd]

/-- Frobenius `A`-bilinearity and spectator commutativity of `circleFrobeniusMul` across any
validated `permSwapValidSaddle` edge `π → π' = π * Equiv.swap da db`. -/
theorem permSwapValidSaddle_comm_circleFrobeniusMul {R : Type*} [CommRing R] (h t : R)
    {m : ℕ} (π π' : Equiv.Perm (Fin m)) (da db d₀ : Fin m)
    (hdab : da ≠ db) (hπ' : π' = π * Equiv.swap da db) (a : QuadExt R h t)
    (f : MultiCircleState R (CycleRep π)) :
    (permSwapValidSaddle π π' da db hdab hπ').toPlanarSaddleEdge.eval h t
        (circleFrobeniusMul h t (cycleRepOf π d₀) a f) =
      circleFrobeniusMul h t (cycleRepOf π' d₀) a
        ((permSwapValidSaddle π π' da db hdab hπ').toPlanarSaddleEdge.eval h t f) := by
  by_cases hsame : cycleRepOf π da = cycleRepOf π db
  · -- 1 → 2 split
    have hss := permSwapEdge_sameSaddle_split π π' da db hdab hπ' hsame
      (cycleRepOf π da) (cycleRepOf π' da) (cycleRepOf π' db) rfl (Or.inl ⟨rfl, rfl⟩)
    rw [hss.eval_eq h t]
    dsimp only [PlanarSaddleEdge.eval]
    have hb_mem : db ∈ permOrbit π da := by
      rw [(cycleRepOf_eq_iff π da db).mp hsame]; exact mem_permOrbit_self π db
    have hsplit := hπ' ▸ permOrbit_mul_swap_split π da db hdab hb_mem
    have he12 : cycleRepOf π' da ≠ cycleRepOf π' db := by
      intro heq
      apply hsplit.1
      rw [(cycleRepOf_eq_iff π' da db).mp heq]; exact mem_permOrbit_self π' db
    have hspec_orb : ∀ x : CycleRep π, x ≠ cycleRepOf π da →
        permOrbit π' x.1 = permOrbit π x.1 := by
      intro x hx
      have hnda : da ∉ permOrbit π x.1 := by
        intro ha; apply hx
        have := (cycleRepOf_eq_iff π x.1 da).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha))
        rwa [cycleRepOf_val] at this
      have hndb : db ∉ permOrbit π x.1 := by
        intro hb; apply hx
        have h1 : permOrbit π da = permOrbit π db := (cycleRepOf_eq_iff π da db).mp hsame
        have ha : da ∈ permOrbit π x.1 := by
          apply mem_permOrbit_symm; rw [h1]; exact mem_permOrbit_symm hb
        exact absurd ha hnda
      rw [hπ']; exact permOrbit_mul_swap_of_not_mem π da db x.1 hnda hndb
    have hspec_ne1 : ∀ x : CycleRep π, x ≠ cycleRepOf π da →
        cycleFwd π π' x ≠ cycleRepOf π' da := by
      intro x hx heq
      have horb := hspec_orb x hx
      have hda_in : da ∈ permOrbit π x.1 := by
        rw [← horb, ← permOrbit_cycleRepOf π' x.1]
        change da ∈ permOrbit π' (cycleFwd π π' x).1
        rw [heq, permOrbit_cycleRepOf]
        exact mem_permOrbit_self π' da
      apply hx
      have := (cycleRepOf_eq_iff π x.1 da).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm hda_in))
      rwa [cycleRepOf_val] at this
    have hspec_ne2 : ∀ x : CycleRep π, x ≠ cycleRepOf π da →
        cycleFwd π π' x ≠ cycleRepOf π' db := by
      intro x hx heq
      have horb := hspec_orb x hx
      have hdb_in : db ∈ permOrbit π x.1 := by
        rw [← horb, ← permOrbit_cycleRepOf π' x.1]
        change db ∈ permOrbit π' (cycleFwd π π' x).1
        rw [heq, permOrbit_cycleRepOf]
        exact mem_permOrbit_self π' db
      apply hx
      have h1 : permOrbit π da = permOrbit π db := (cycleRepOf_eq_iff π da db).mp hsame
      have hda_in : da ∈ permOrbit π x.1 := by
        apply mem_permOrbit_symm; rw [h1]; exact mem_permOrbit_symm hdb_in
      have := (cycleRepOf_eq_iff π x.1 da).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm hda_in))
      rwa [cycleRepOf_val] at this
    by_cases hd0 : cycleRepOf π d₀ = cycleRepOf π da
    · have hd0_mem : d₀ ∈ permOrbit π' da ∪ permOrbit π' db := by
        rw [← hsplit.2.2, ← (cycleRepOf_eq_iff π d₀ da).mp hd0]
        exact mem_permOrbit_self π d₀
      have hd0' : cycleRepOf π' d₀ = cycleRepOf π' da ∨
          cycleRepOf π' d₀ = cycleRepOf π' db := by
        rcases Finset.mem_union.mp hd0_mem with h1 | h2
        · left; exact (cycleRepOf_eq_iff π' d₀ da).mpr (permOrbit_eq_of_mem h1)
        · right; exact (cycleRepOf_eq_iff π' d₀ db).mpr (permOrbit_eq_of_mem h2)
      rw [hd0]
      rcases hd0' with hd01 | hd02
      · rw [hd01]
        funext σ₂
        simp only [multiCircleSplit_apply, circleFrobeniusMul_apply, boolSum]
        have hlhs : ∀ b_in : Bool,
            liftSplitState (cycleFwd π π') (cycleRepOf π da) σ₂ b_in (cycleRepOf π da) = b_in := by
          intro b_in; simp [liftSplitState]
        simp only [hlhs, update_liftSplitState_cin,
          liftSplitState_update_out (cycleFwd π π') (cycleRepOf π da) (cycleRepOf π' da) hspec_ne1,
          Function.update_self, Function.update_of_ne he12.symm]
        cases σ₂ (cycleRepOf π' da) <;> cases σ₂ (cycleRepOf π' db) <;>
          (dsimp only [frobeniusComulCoeff, frobeniusActCoeff]; ring)
      · rw [hd02]
        funext σ₂
        simp only [multiCircleSplit_apply, circleFrobeniusMul_apply, boolSum]
        have hlhs : ∀ b_in : Bool,
            liftSplitState (cycleFwd π π') (cycleRepOf π da) σ₂ b_in (cycleRepOf π da) = b_in := by
          intro b_in; simp [liftSplitState]
        simp only [hlhs, update_liftSplitState_cin,
          liftSplitState_update_out (cycleFwd π π') (cycleRepOf π da) (cycleRepOf π' db) hspec_ne2,
          Function.update_self, Function.update_of_ne he12]
        cases σ₂ (cycleRepOf π' da) <;> cases σ₂ (cycleRepOf π' db) <;>
          (dsimp only [frobeniusComulCoeff, frobeniusActCoeff]; ring)
    · -- spectator circle in split
      have hfwd_c0 : cycleRepOf π' d₀ = cycleFwd π π' (cycleRepOf π d₀) := by
        have hnda : da ∉ permOrbit π d₀ := by
          intro ha; apply hd0
          exact (cycleRepOf_eq_iff π d₀ da).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha))
        have hndb : db ∉ permOrbit π d₀ := by
          intro hb; apply hd0
          have h1 : permOrbit π da = permOrbit π db := (cycleRepOf_eq_iff π da db).mp hsame
          have ha : da ∈ permOrbit π d₀ := by
            apply mem_permOrbit_symm; rw [h1]; exact mem_permOrbit_symm hb
          exact (cycleRepOf_eq_iff π d₀ da).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha))
        have horb_d0 : permOrbit π' d₀ = permOrbit π d₀ := by
          rw [hπ']; exact permOrbit_mul_swap_of_not_mem π da db d₀ hnda hndb
        apply (cycleRepOf_eq_iff π' d₀ (cycleRepOf π d₀).1).mpr
        rw [horb_d0, hspec_orb (cycleRepOf π d₀) hd0, permOrbit_cycleRepOf π d₀]
      have hinj : ∀ x : CycleRep π, x ≠ cycleRepOf π da →
          (cycleFwd π π' x = cycleFwd π π' (cycleRepOf π d₀) ↔ x = cycleRepOf π d₀) := by
        intro x hx
        constructor
        · intro heq
          apply Subtype.ext
          have hx_val := cycleFwd_val_eq_of_orbit_eq (hspec_orb x hx)
          have hc0_val := cycleFwd_val_eq_of_orbit_eq (hspec_orb (cycleRepOf π d₀) hd0)
          rw [← hx_val, heq, hc0_val]
        · rintro rfl; rfl
      rw [hfwd_c0]
      funext σ₂
      simp only [multiCircleSplit_apply, circleFrobeniusMul_apply, boolSum]
      have hlhs : ∀ b_in : Bool,
          liftSplitState (cycleFwd π π') (cycleRepOf π da) σ₂ b_in (cycleRepOf π d₀) =
            σ₂ (cycleFwd π π' (cycleRepOf π d₀)) := by
        intro b_in; unfold liftSplitState; simp [hd0]
      simp only [hlhs,
        liftSplitState_update_spec (cycleFwd π π') (cycleRepOf π da) (cycleRepOf π d₀) hd0 hinj,
        Function.update_of_ne (hspec_ne1 (cycleRepOf π d₀) hd0).symm,
        Function.update_of_ne (hspec_ne2 (cycleRepOf π d₀) hd0).symm]
      ring
  · -- 2 → 1 merge
    have hne12 : cycleRepOf π da ≠ cycleRepOf π db := hsame
    rw [permSwapEdge_eq_merge π π' da db hdab hπ' hsame]
    dsimp only [PlanarSaddleEdge.eval]
    have hb_not_mem : db ∉ permOrbit π da := by
      intro hb; apply hsame
      exact (cycleRepOf_eq_iff π da db).mpr (permOrbit_eq_of_mem hb).symm
    have hmerge := hπ' ▸ permOrbit_mul_swap_merge π da db hb_not_mem
    have hspec_orb : ∀ x : CycleRep π, x ≠ cycleRepOf π da → x ≠ cycleRepOf π db →
        permOrbit π' x.1 = permOrbit π x.1 := by
      intro x hx1 hx2
      have hna : da ∉ permOrbit π x.1 := by
        intro ha; apply hx1
        have := (cycleRepOf_eq_iff π x.1 da).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha))
        rwa [cycleRepOf_val] at this
      have hnb : db ∉ permOrbit π x.1 := by
        intro hb; apply hx2
        have := (cycleRepOf_eq_iff π x.1 db).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm hb))
        rwa [cycleRepOf_val] at this
      rw [hπ']; exact permOrbit_mul_swap_of_not_mem π da db x.1 hna hnb
    have hspec_ne_out : ∀ x : CycleRep π, x ≠ cycleRepOf π da → x ≠ cycleRepOf π db →
        cycleFwd π π' x ≠ cycleRepOf π' da := by
      intro x hx1 hx2 heq
      have horb := hspec_orb x hx1 hx2
      have ha_mem : da ∈ permOrbit π x.1 := by
        rw [← horb, ← permOrbit_cycleRepOf π' x.1]
        change da ∈ permOrbit π' (cycleFwd π π' x).1
        rw [heq, permOrbit_cycleRepOf]
        exact mem_permOrbit_self π' da
      apply hx1
      have := (cycleRepOf_eq_iff π x.1 da).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha_mem))
      rwa [cycleRepOf_val] at this
    by_cases hd1 : cycleRepOf π d₀ = cycleRepOf π da
    · have hd0_out : cycleRepOf π' d₀ = cycleRepOf π' da := by
        apply (cycleRepOf_eq_iff π' d₀ da).mpr
        apply permOrbit_eq_of_mem
        rw [hmerge.1]
        apply Finset.mem_union_left
        rw [← (cycleRepOf_eq_iff π d₀ da).mp hd1]
        exact mem_permOrbit_self π d₀
      rw [hd1, hd0_out]
      funext σ₂
      simp only [multiCircleMerge_apply, circleFrobeniusMul_apply, boolSum]
      have hlhs : ∀ b₁ b₂ : Bool,
          liftMergeState (cycleFwd π π') (cycleRepOf π da) (cycleRepOf π db) σ₂ b₁ b₂
            (cycleRepOf π da) = b₁ := by
        intro b₁ b₂; simp [liftMergeState]
      simp only [hlhs, update_liftMergeState_c1,
        liftMergeState_update_cout (cycleFwd π π') (cycleRepOf π da) (cycleRepOf π db)
          (cycleRepOf π' da) hspec_ne_out,
        Function.update_self]
      cases σ₂ (cycleRepOf π' da) <;>
        (dsimp only [frobeniusMulCoeff, frobeniusActCoeff]; ring)
    · by_cases hd2 : cycleRepOf π d₀ = cycleRepOf π db
      · have hd0_out : cycleRepOf π' d₀ = cycleRepOf π' da := by
          apply (cycleRepOf_eq_iff π' d₀ da).mpr
          apply permOrbit_eq_of_mem
          rw [hmerge.1]
          apply Finset.mem_union_right
          rw [← (cycleRepOf_eq_iff π d₀ db).mp hd2]
          exact mem_permOrbit_self π d₀
        rw [hd2, hd0_out]
        funext σ₂
        simp only [multiCircleMerge_apply, circleFrobeniusMul_apply, boolSum]
        have hlhs : ∀ b₁ b₂ : Bool,
            liftMergeState (cycleFwd π π') (cycleRepOf π da) (cycleRepOf π db) σ₂ b₁ b₂
              (cycleRepOf π db) = b₂ := by
          intro b₁ b₂; unfold liftMergeState; simp [hne12.symm]
        simp only [hlhs,
          update_liftMergeState_c2 (cycleFwd π π') (cycleRepOf π da) (cycleRepOf π db) hne12,
          liftMergeState_update_cout (cycleFwd π π') (cycleRepOf π da) (cycleRepOf π db)
            (cycleRepOf π' da) hspec_ne_out,
          Function.update_self]
        cases σ₂ (cycleRepOf π' da) <;>
          (dsimp only [frobeniusMulCoeff, frobeniusActCoeff]; ring)
      · -- spectator circle in merge
        have hfwd_c0 : cycleRepOf π' d₀ = cycleFwd π π' (cycleRepOf π d₀) := by
          have hna : da ∉ permOrbit π d₀ := by
            intro ha; apply hd1
            exact (cycleRepOf_eq_iff π d₀ da).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm ha))
          have hnb : db ∉ permOrbit π d₀ := by
            intro hb; apply hd2
            exact (cycleRepOf_eq_iff π d₀ db).mpr (permOrbit_eq_of_mem (mem_permOrbit_symm hb))
          have horb_d0 : permOrbit π' d₀ = permOrbit π d₀ := by
            rw [hπ']; exact permOrbit_mul_swap_of_not_mem π da db d₀ hna hnb
          apply (cycleRepOf_eq_iff π' d₀ (cycleRepOf π d₀).1).mpr
          rw [horb_d0, hspec_orb (cycleRepOf π d₀) hd1 hd2, permOrbit_cycleRepOf π d₀]
        have hinj : ∀ x : CycleRep π, x ≠ cycleRepOf π da → x ≠ cycleRepOf π db →
            (cycleFwd π π' x = cycleFwd π π' (cycleRepOf π d₀) ↔ x = cycleRepOf π d₀) := by
          intro x hx1 hx2
          constructor
          · intro heq
            apply Subtype.ext
            have hx_val := cycleFwd_val_eq_of_orbit_eq (hspec_orb x hx1 hx2)
            have hc0_val := cycleFwd_val_eq_of_orbit_eq (hspec_orb (cycleRepOf π d₀) hd1 hd2)
            rw [← hx_val, heq, hc0_val]
          · rintro rfl; rfl
        rw [hfwd_c0]
        funext σ₂
        simp only [multiCircleMerge_apply, circleFrobeniusMul_apply, boolSum]
        have hlhs : ∀ b₁ b₂ : Bool,
            liftMergeState (cycleFwd π π') (cycleRepOf π da) (cycleRepOf π db) σ₂ b₁ b₂
              (cycleRepOf π d₀) = σ₂ (cycleFwd π π' (cycleRepOf π d₀)) := by
          intro b₁ b₂; unfold liftMergeState; simp [hd1, hd2]
        simp only [hlhs,
          liftMergeState_update_spec (cycleFwd π π') (cycleRepOf π da) (cycleRepOf π db)
            (cycleRepOf π d₀) hd1 hd2 hinj,
          Function.update_of_ne (hspec_ne_out (cycleRepOf π d₀) hd1 hd2).symm]
        ring

/-- **Universal Basepoint Frobenius Dart Action (`diagramDartMulEndo`)**:
for *every* dart `d₀ : Fin m` of *every* `n`-crossing diagram `D : CheckerboardLinkDiagram n m`
and *every* `a : QuadExt R h t`, multiplying the smoothed circle containing dart `d₀` at each
vertex `v : CubeVertex n` by `a` defines a strict `NatChainEndo (D.toNatCochainComplex R h t)`. -/
def diagramDartMulEndo {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (a : QuadExt R h t) :
    NatChainEndo (D.toNatCochainComplex R h t) where
  f k :=
    { toFun := fun x v =>
        circleFrobeniusMul h t (cycleRepOf (smoothedPerm D v.1) d₀) a (x v)
      map_add' := fun x y => by
        funext v; exact map_add _ (x v) (y v)
      map_smul' := fun r x => by
        funext v; exact map_smul _ r (x v) }
  comm k := by
    refine LinearMap.ext (fun x => funext (fun w => ?_))
    let x' : DiagramDegObj R D k := x
    change ((D.toNatCochainComplex R h t).d k
        (fun v => circleFrobeniusMul h t (cycleRepOf (smoothedPerm D v.1) d₀) a (x' v)) w :
        MultiCircleState R (CycleRep (smoothedPerm D w.1))) =
      circleFrobeniusMul h t (cycleRepOf (smoothedPerm D w.1) d₀) a
        ((D.toNatCochainComplex R h t).d k x' w)
    rw [diagramToNatComplex_d_apply, diagramToNatComplex_d_apply, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hwi : w.1 i = true
    · simp only [hwi, ↓reduceDIte, map_smul]
      congr 1
      have hvw : cubeWeight (Function.update w.1 i false) = k := by
        have h1 := cubeWeight_update_false_add_one w.1 i hwi
        omega
      simp only [hvw, ↓reduceDIte]
      exact permSwapValidSaddle_comm_circleFrobeniusMul h t
        (smoothedPerm D (Function.update w.1 i false)) (smoothedPerm D w.1)
        (D.dartA i) (D.dartB i) d₀ (D.dart_ne i)
        (smoothedPerm_step D w.1 i hwi) a (x' ⟨Function.update w.1 i false, hvw⟩)
    · simp only [hwi, Bool.false_eq_true, ↓reduceDIte, map_zero]; rfl

/-! ### `SameBaseCycles` & `SameBasePlusBigon` Universal Frobenius Saddle Intertwiners -/

/-- Cycle-minimum comparison witness showing `P : Equiv.Perm (Fin M)` has the exact same smoothed
circles as `q : Equiv.Perm (Fin m)` along an injective dart embedding `emb : Fin m → Fin M`. -/
structure SameBaseCycles {m M : ℕ} (emb : Fin m → Fin M)
    (q : Equiv.Perm (Fin m)) (P : Equiv.Perm (Fin M)) : Prop where
  hinj : Function.Injective emb
  hmin : ∀ x : Fin m, cycleMin P (emb x) = emb (cycleMin q x)
  hsurj : ∀ C : CycleRep P, ∃ c : CycleRep q, C.1 = emb c.1

theorem SameBaseCycles.refl {m : ℕ} (q : Equiv.Perm (Fin m)) :
    SameBaseCycles id q q where
  hinj := Function.injective_id
  hmin _ := rfl
  hsurj c := ⟨c, rfl⟩

theorem SameBaseCycles.ofEq {m M : ℕ} {emb : Fin m → Fin M}
    {q : Equiv.Perm (Fin m)} {P₁ P₂ : Equiv.Perm (Fin M)}
    (H : SameBaseCycles emb q P₁) (hP : P₁ = P₂) :
    SameBaseCycles emb q P₂ :=
  hP ▸ H

theorem SameBaseCycles.subdivide {m M : ℕ} {emb : Fin m → Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBaseCycles emb q P) (d : Fin M) :
    SameBaseCycles (Fin.castSucc ∘ emb) q (subdividePerm P d) where
  hinj _ _ h := H.hinj (Fin.castSucc_inj.mp h)
  hmin x := by
    dsimp only [Function.comp_apply]
    rw [cycleMin_subdividePerm_castSucc, H.hmin]
  hsurj C := by
    by_cases hlast : C.1 = Fin.last M
    · have hc := C.2
      change cycleMin (subdividePerm P d) C.1 = C.1 at hc
      rw [hlast, cycleMin_subdividePerm_last] at hc
      exact absurd hc (Fin.castSucc_ne_last _)
    · have hlt : C.1.1 < M :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp C.1.2) (fun h => hlast (Fin.ext h))
      let y : Fin M := ⟨C.1.1, hlt⟩
      have hy_eq : C.1 = y.castSucc := Fin.ext rfl
      have hc := C.2
      change cycleMin (subdividePerm P d) C.1 = C.1 at hc
      rw [hy_eq, cycleMin_subdividePerm_castSucc] at hc
      have hy_min : cycleMin P y = y := Fin.castSucc_inj.mp hc
      obtain ⟨c, hc_emb⟩ := H.hsurj ⟨y, hy_min⟩
      exact ⟨c, hy_eq.trans (congrArg Fin.castSucc hc_emb)⟩

def SameBaseCycles.baseRep {m M : ℕ} {emb : Fin m → Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBaseCycles emb q P) (c : CycleRep q) : CycleRep P :=
  ⟨emb c.1, by rw [H.hmin, c.2]⟩

theorem SameBaseCycles.baseRep_inj {m M : ℕ} {emb : Fin m → Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBaseCycles emb q P) : Function.Injective H.baseRep := by
  intro c₁ c₂ h
  exact Subtype.ext (H.hinj (congrArg Subtype.val h))

theorem SameBaseCycles.baseRep_cycleRepOf {m M : ℕ} {emb : Fin m → Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBaseCycles emb q P) (x : Fin m) :
    H.baseRep (cycleRepOf q x) = cycleRepOf P (emb x) := by
  apply Subtype.ext
  exact (H.hmin x).symm

def SameBaseCycles.cycleEquiv {m M : ℕ} {emb : Fin m → Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBaseCycles emb q P) : CycleRep q ≃ CycleRep P where
  toFun := H.baseRep
  invFun C := Classical.choose (H.hsurj C)
  left_inv c := Subtype.ext (H.hinj (Classical.choose_spec (H.hsurj (H.baseRep c))).symm)
  right_inv C := Subtype.ext (Classical.choose_spec (H.hsurj C)).symm

/-- `R`-linear isomorphism `MultiCircleState R (CycleRep q) ≃ₗ[R] MultiCircleState R (CycleRep P)`
whose forward direction (`toFun`) pulls back solely along `H.baseRep` (zero `Classical.choose`). -/
def SameBaseCycles.stateBackEquiv {m M : ℕ} {emb : Fin m → Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBaseCycles emb q P) (R : Type u) [CommRing R] :
    MultiCircleState R (CycleRep q) ≃ₗ[R] MultiCircleState R (CycleRep P) where
  toFun g τ := g (fun c => τ (H.baseRep c))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f σ := f (fun C => σ (H.cycleEquiv.symm C))
  left_inv g := by
    funext σ; dsimp only; congr 1; funext c
    exact congrArg σ (H.cycleEquiv.symm_apply_apply c)
  right_inv f := by
    funext τ; dsimp only; congr 1; funext C
    exact congrArg τ (H.cycleEquiv.apply_symm_apply C)

@[simp]
theorem SameBaseCycles.stateBackEquiv_apply {m M : ℕ} {emb : Fin m → Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBaseCycles emb q P) (R : Type u) [CommRing R]
    (g : MultiCircleState R (CycleRep q)) (τ : CycleRep P → Bool) :
    H.stateBackEquiv R g τ = g (fun c => τ (H.baseRep c)) := rfl

/-- **Universal `SameBaseCycles` Saddle Intertwining Theorem**. -/
theorem sameBaseCycles_intertwines_permSwap {R : Type u} [CommRing R] (h t : R)
    {m M : ℕ} {emb : Fin m → Fin M}
    {q₁ q₂ : Equiv.Perm (Fin m)} {P₁ P₂ : Equiv.Perm (Fin M)}
    (H₁ : SameBaseCycles emb q₁ P₁) (H₂ : SameBaseCycles emb q₂ P₂)
    (x y : Fin m) (hxy : x ≠ y) (hq : q₂ = q₁ * Equiv.swap x y)
    (X Y : Fin M) (hXY : X ≠ Y) (hP : P₂ = P₁ * Equiv.swap X Y)
    (hp₁ : (cycleRepOf P₁ X = H₁.baseRep (cycleRepOf q₁ x) ∧
            cycleRepOf P₁ Y = H₁.baseRep (cycleRepOf q₁ y)) ∨
           (cycleRepOf P₁ X = H₁.baseRep (cycleRepOf q₁ y) ∧
            cycleRepOf P₁ Y = H₁.baseRep (cycleRepOf q₁ x)))
    (hp₂ : (cycleRepOf P₂ X = H₂.baseRep (cycleRepOf q₂ x) ∧
            cycleRepOf P₂ Y = H₂.baseRep (cycleRepOf q₂ y)) ∨
           (cycleRepOf P₂ X = H₂.baseRep (cycleRepOf q₂ y) ∧
            cycleRepOf P₂ Y = H₂.baseRep (cycleRepOf q₂ x)))
    (g : MultiCircleState R (CycleRep q₁)) :
    (permSwapValidSaddle P₁ P₂ X Y hXY hP).toPlanarSaddleEdge.eval h t
        (H₁.stateBackEquiv R g) =
      H₂.stateBackEquiv R
        ((permSwapValidSaddle q₁ q₂ x y hxy hq).toPlanarSaddleEdge.eval h t g) := by
  have hfwd_all : ∀ c : CycleRep q₁,
      cycleFwd P₁ P₂ (H₁.baseRep c) = H₂.baseRep (cycleFwd q₁ q₂ c) := by
    intro c; apply Subtype.ext
    change cycleMin P₂ (emb c.1) = emb (cycleMin q₂ c.1)
    exact H₂.hmin c.1
  by_cases hsame : cycleRepOf q₁ x = cycleRepOf q₁ y
  · -- 1 → 2 split
    have hPX : cycleRepOf P₁ X = H₁.baseRep (cycleRepOf q₁ x) := by
      rcases hp₁ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · rwa [hsame]
    have hPY : cycleRepOf P₁ Y = H₁.baseRep (cycleRepOf q₁ x) := by
      rcases hp₁ with ⟨_, h2⟩ | ⟨_, h2⟩
      · rwa [← hsame] at h2
      · exact h2
    have hPsame : cycleRepOf P₁ X = cycleRepOf P₁ Y := hPX.trans hPY.symm
    have hss_q := permSwapEdge_sameSaddle_split q₁ q₂ x y hxy hq hsame
      (cycleRepOf q₁ x) (cycleRepOf q₂ x) (cycleRepOf q₂ y) rfl (Or.inl ⟨rfl, rfl⟩)
    have hpairP :
        (H₂.baseRep (cycleRepOf q₂ x) = cycleRepOf P₂ X ∧
         H₂.baseRep (cycleRepOf q₂ y) = cycleRepOf P₂ Y) ∨
        (H₂.baseRep (cycleRepOf q₂ x) = cycleRepOf P₂ Y ∧
         H₂.baseRep (cycleRepOf q₂ y) = cycleRepOf P₂ X) := by
      rcases hp₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
    have hss_P := permSwapEdge_sameSaddle_split P₁ P₂ X Y hXY hP hPsame
      (H₁.baseRep (cycleRepOf q₁ x))
      (H₂.baseRep (cycleRepOf q₂ x)) (H₂.baseRep (cycleRepOf q₂ y))
      hPX.symm hpairP
    rw [hss_q.eval_eq h t, hss_P.eval_eq h t]
    funext τ
    dsimp only [PlanarSaddleEdge.eval, SameBaseCycles.stateBackEquiv_apply,
      multiCircleSplit_apply, boolSum]
    have hst : ∀ b_in : Bool,
        (fun c => liftSplitState (cycleFwd P₁ P₂) (H₁.baseRep (cycleRepOf q₁ x))
          τ b_in (H₁.baseRep c)) =
        liftSplitState (cycleFwd q₁ q₂) (cycleRepOf q₁ x)
          (fun c' => τ (H₂.baseRep c')) b_in := by
      intro b_in; funext c
      unfold liftSplitState
      by_cases hc : c = cycleRepOf q₁ x
      · subst hc; simp
      · have hneP : H₁.baseRep c ≠ H₁.baseRep (cycleRepOf q₁ x) :=
          fun h => hc (H₁.baseRep_inj h)
        simp [hc, hneP, hfwd_all c]
    rw [hst false, hst true]
  · -- 2 → 1 merge
    have hPne : cycleRepOf P₁ X ≠ cycleRepOf P₁ Y := by
      intro heq
      apply hsame
      rcases hp₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact H₁.baseRep_inj (h1.symm.trans (heq.trans h2))
      · exact (H₁.baseRep_inj (h1.symm.trans (heq.trans h2))).symm
    have hq_out : cycleRepOf q₂ y = cycleRepOf q₂ x := by
      have hy_not : y ∉ permOrbit q₁ x := by
        intro hy; apply hsame
        exact (cycleRepOf_eq_iff q₁ x y).mpr (permOrbit_eq_of_mem hy).symm
      have hm := hq ▸ permOrbit_mul_swap_merge q₁ x y hy_not
      exact (cycleRepOf_eq_iff q₂ y x).mpr (hm.2.trans hm.1.symm)
    have hPX_out : H₂.baseRep (cycleRepOf q₂ x) = cycleRepOf P₂ X := by
      rcases hp₂ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1.symm
      · rw [hq_out] at h1; exact h1.symm
    have hpairP :
        (H₁.baseRep (cycleRepOf q₁ x) = cycleRepOf P₁ X ∧
         H₁.baseRep (cycleRepOf q₁ y) = cycleRepOf P₁ Y) ∨
        (H₁.baseRep (cycleRepOf q₁ x) = cycleRepOf P₁ Y ∧
         H₁.baseRep (cycleRepOf q₁ y) = cycleRepOf P₁ X) := by
      rcases hp₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
    have hss_P := permSwapEdge_sameSaddle_merge P₁ P₂ X Y hXY hP hPne
      (H₁.baseRep (cycleRepOf q₁ x)) (H₁.baseRep (cycleRepOf q₁ y))
      (H₂.baseRep (cycleRepOf q₂ x)) hpairP hPX_out
    rw [permSwapEdge_eq_merge q₁ q₂ x y hxy hq hsame, hss_P.eval_eq h t]
    funext τ
    dsimp only [PlanarSaddleEdge.eval, SameBaseCycles.stateBackEquiv_apply,
      multiCircleMerge_apply, boolSum]
    have hst : ∀ b₁ b₂ : Bool,
        (fun c => liftMergeState (cycleFwd P₁ P₂)
          (H₁.baseRep (cycleRepOf q₁ x)) (H₁.baseRep (cycleRepOf q₁ y))
          τ b₁ b₂ (H₁.baseRep c)) =
        liftMergeState (cycleFwd q₁ q₂) (cycleRepOf q₁ x) (cycleRepOf q₁ y)
          (fun c' => τ (H₂.baseRep c')) b₁ b₂ := by
      intro b₁ b₂; funext c
      unfold liftMergeState
      by_cases hc1 : c = cycleRepOf q₁ x
      · subst hc1; simp
      · have hne1 : H₁.baseRep c ≠ H₁.baseRep (cycleRepOf q₁ x) :=
          fun h => hc1 (H₁.baseRep_inj h)
        by_cases hc2 : c = cycleRepOf q₁ y
        · subst hc2; simp [hc1, hne1]
        · have hne2 : H₁.baseRep c ≠ H₁.baseRep (cycleRepOf q₁ y) :=
            fun h => hc2 (H₁.baseRep_inj h)
          simp [hc1, hc2, hne1, hne2, hfwd_all c]
    simp only [hst]

/-- Cycle-minimum comparison witness showing `P : Equiv.Perm (Fin M)` consists of the circles of
`q : Equiv.Perm (Fin m)` along `emb : Fin m → Fin M` together with one isolated bigon circle whose
cycle minimum is `u_iso : Fin M`. -/
structure SameBasePlusBigon {m M : ℕ} (emb : Fin m → Fin M) (u_iso : Fin M)
    (q : Equiv.Perm (Fin m)) (P : Equiv.Perm (Fin M)) : Prop where
  hinj : Function.Injective emb
  hu_ne : ∀ x : Fin m, emb x ≠ u_iso
  hmin : ∀ x : Fin m, cycleMin P (emb x) = emb (cycleMin q x)
  hmin_iso : cycleMin P u_iso = u_iso
  hsurj : ∀ C : CycleRep P, C.1 = u_iso ∨ ∃ c : CycleRep q, C.1 = emb c.1

theorem SameBasePlusBigon.ofLift {m : ℕ} (q : Equiv.Perm (Fin m)) :
    SameBasePlusBigon Fin.castSucc (Fin.last m) q (liftFinPerm q) where
  hinj _ _ h := Fin.castSucc_inj.mp h
  hu_ne x := Fin.castSucc_ne_last x
  hmin x := cycleMin_liftFinPerm_castSucc q x
  hmin_iso := cycleMin_liftFinPerm_last q
  hsurj C := by
    by_cases hlast : C.1 = Fin.last m
    · exact Or.inl hlast
    · have hlt : C.1.1 < m :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp C.1.2) (fun h => hlast (Fin.ext h))
      let y : Fin m := ⟨C.1.1, hlt⟩
      have hy_eq : C.1 = y.castSucc := Fin.ext rfl
      have hc := C.2
      change cycleMin (liftFinPerm q) C.1 = C.1 at hc
      rw [hy_eq, cycleMin_liftFinPerm_castSucc] at hc
      exact Or.inr ⟨⟨y, Fin.castSucc_inj.mp hc⟩, hy_eq⟩

theorem SameBasePlusBigon.ofEq {m M : ℕ} {emb : Fin m → Fin M} {u_iso : Fin M}
    {q : Equiv.Perm (Fin m)} {P₁ P₂ : Equiv.Perm (Fin M)}
    (H : SameBasePlusBigon emb u_iso q P₁) (hP : P₁ = P₂) :
    SameBasePlusBigon emb u_iso q P₂ :=
  hP ▸ H

theorem SameBasePlusBigon.subdivideBigon {m M : ℕ} {emb : Fin m → Fin M} {u_iso : Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBasePlusBigon emb u_iso q P)
    (d : Fin M) (hd : cycleMin P d = u_iso) :
    SameBasePlusBigon (Fin.castSucc ∘ emb) u_iso.castSucc q (subdividePerm P d) where
  hinj _ _ h := H.hinj (Fin.castSucc_inj.mp h)
  hu_ne x h := H.hu_ne x (Fin.castSucc_inj.mp h)
  hmin x := by
    dsimp only [Function.comp_apply]
    rw [cycleMin_subdividePerm_castSucc, H.hmin]
  hmin_iso := by
    rw [cycleMin_subdividePerm_castSucc, H.hmin_iso]
  hsurj C := by
    by_cases hlast : C.1 = Fin.last M
    · have hc := C.2
      change cycleMin (subdividePerm P d) C.1 = C.1 at hc
      rw [hlast, cycleMin_subdividePerm_last, hd] at hc
      exact absurd hc (Fin.castSucc_ne_last _)
    · have hlt : C.1.1 < M :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp C.1.2) (fun h => hlast (Fin.ext h))
      let y : Fin M := ⟨C.1.1, hlt⟩
      have hy_eq : C.1 = y.castSucc := Fin.ext rfl
      have hc := C.2
      change cycleMin (subdividePerm P d) C.1 = C.1 at hc
      rw [hy_eq, cycleMin_subdividePerm_castSucc] at hc
      rcases H.hsurj ⟨y, Fin.castSucc_inj.mp hc⟩ with hy_iso | ⟨c, hc_emb⟩
      · exact Or.inl (hy_eq.trans (congrArg Fin.castSucc hy_iso))
      · exact Or.inr ⟨c, hy_eq.trans (congrArg Fin.castSucc hc_emb)⟩

def SameBasePlusBigon.isoRep {m M : ℕ} {emb : Fin m → Fin M} {u_iso : Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBasePlusBigon emb u_iso q P) : CycleRep P :=
  ⟨u_iso, H.hmin_iso⟩

def SameBasePlusBigon.baseRep {m M : ℕ} {emb : Fin m → Fin M} {u_iso : Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBasePlusBigon emb u_iso q P) (c : CycleRep q) : CycleRep P :=
  ⟨emb c.1, by rw [H.hmin, c.2]⟩

theorem SameBasePlusBigon.baseRep_inj {m M : ℕ} {emb : Fin m → Fin M} {u_iso : Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBasePlusBigon emb u_iso q P) : Function.Injective H.baseRep := by
  intro c₁ c₂ h
  exact Subtype.ext (H.hinj (congrArg Subtype.val h))

theorem SameBasePlusBigon.baseRep_ne_isoRep {m M : ℕ} {emb : Fin m → Fin M} {u_iso : Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBasePlusBigon emb u_iso q P) (c : CycleRep q) :
    H.baseRep c ≠ H.isoRep := by
  intro h
  exact H.hu_ne c.1 (congrArg Subtype.val h)

theorem SameBasePlusBigon.baseRep_cycleRepOf {m M : ℕ} {emb : Fin m → Fin M} {u_iso : Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBasePlusBigon emb u_iso q P) (x : Fin m) :
    H.baseRep (cycleRepOf q x) = cycleRepOf P (emb x) := by
  apply Subtype.ext
  exact (H.hmin x).symm

def SameBasePlusBigon.cycleEquiv {m M : ℕ} {emb : Fin m → Fin M} {u_iso : Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBasePlusBigon emb u_iso q P) : Option (CycleRep q) ≃ CycleRep P where
  toFun
    | none => H.isoRep
    | some c => H.baseRep c
  invFun C :=
    if h : C.1 = u_iso then none
    else some (Classical.choose ((H.hsurj C).resolve_left h))
  left_inv
    | none => by
        change (if h : u_iso = u_iso then none else _) = none
        simp
    | some c => by
        have hne : emb c.1 ≠ u_iso := H.hu_ne c.1
        change (if h : emb c.1 = u_iso then none else _) = some c
        simp only [hne, ↓reduceDIte]
        congr 1
        exact Subtype.ext
          (H.hinj (Classical.choose_spec ((H.hsurj (H.baseRep c)).resolve_left hne)).symm)
  right_inv C := by
    dsimp only
    by_cases h : C.1 = u_iso
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext h.symm
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext (Classical.choose_spec ((H.hsurj C).resolve_left h)).symm

/-- `R`-linear isomorphism
`(ULift.{u} (Fin 2) → MultiCircleState R (CycleRep q)) ≃ₗ[R] MultiCircleState R (CycleRep P)`. -/
def SameBasePlusBigon.stateBackEquiv {m M : ℕ} {emb : Fin m → Fin M} {u_iso : Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBasePlusBigon emb u_iso q P) (R : Type u) [CommRing R] :
    (ULift.{u} (Fin 2) → MultiCircleState R (CycleRep q)) ≃ₗ[R]
      MultiCircleState R (CycleRep P) where
  toFun φ τ :=
    φ (ULift.up (if τ H.isoRep = true then (1 : Fin 2) else 0)) (fun c => τ (H.baseRep c))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f idx σ :=
    f (fun C =>
      match H.cycleEquiv.symm C with
      | none => decide (idx.down = 1)
      | some c => σ c)
  left_inv φ := by
    funext idx σ
    have hiso : H.cycleEquiv.symm H.isoRep = none :=
      H.cycleEquiv.symm_apply_apply none
    have hbase : ∀ c : CycleRep q, H.cycleEquiv.symm (H.baseRep c) = some c :=
      fun c => H.cycleEquiv.symm_apply_apply (some c)
    dsimp only
    simp only [hiso, hbase]
    rcases idx with ⟨i⟩
    fin_cases i <;> rfl
  right_inv f := by
    funext τ
    dsimp only
    congr 1
    funext C
    have hC := H.cycleEquiv.apply_symm_apply C
    rcases hsymm : H.cycleEquiv.symm C with _ | c
    · rw [hsymm] at hC
      change H.isoRep = C at hC
      rw [← hC]
      cases τ H.isoRep <;> rfl
    · rw [hsymm] at hC
      change H.baseRep c = C at hC
      rw [← hC]

@[simp]
theorem SameBasePlusBigon.stateBackEquiv_apply {m M : ℕ} {emb : Fin m → Fin M} {u_iso : Fin M}
    {q : Equiv.Perm (Fin m)} {P : Equiv.Perm (Fin M)}
    (H : SameBasePlusBigon emb u_iso q P) (R : Type u) [CommRing R]
    (φ : ULift.{u} (Fin 2) → MultiCircleState R (CycleRep q)) (τ : CycleRep P → Bool) :
    H.stateBackEquiv R φ τ =
      φ (ULift.up (if τ H.isoRep = true then (1 : Fin 2) else 0)) (fun c => τ (H.baseRep c)) := rfl

/-- Spectator-bigon saddle intertwining across `P₁ → P₂` when `H₁, H₂` carry an isolated bigon
circle `u_iso` untouched by `Equiv.swap (emb x) (emb y)`. -/
theorem sameBasePlusBigon_intertwines_spectator_permSwap
    {R : Type u} [CommRing R] (h t : R)
    {m M : ℕ} {emb : Fin m → Fin M} {u_iso : Fin M}
    {q₁ q₂ : Equiv.Perm (Fin m)} {P₁ P₂ : Equiv.Perm (Fin M)}
    (H₁ : SameBasePlusBigon emb u_iso q₁ P₁)
    (H₂ : SameBasePlusBigon emb u_iso q₂ P₂)
    (x y : Fin m) (hxy : x ≠ y) (hq : q₂ = q₁ * Equiv.swap x y)
    (hXY : emb x ≠ emb y)
    (hP : P₂ = P₁ * Equiv.swap (emb x) (emb y))
    (φ : ULift.{u} (Fin 2) → MultiCircleState R (CycleRep q₁)) :
    (permSwapValidSaddle P₁ P₂ (emb x) (emb y) hXY hP).toPlanarSaddleEdge.eval h t
      (H₁.stateBackEquiv R φ) =
      H₂.stateBackEquiv R
        (fun idx =>
          (permSwapValidSaddle q₁ q₂ x y hxy hq).toPlanarSaddleEdge.eval h t (φ idx)) := by
  have hfwd_all : ∀ c : CycleRep q₁,
      cycleFwd P₁ P₂ (H₁.baseRep c) = H₂.baseRep (cycleFwd q₁ q₂ c) := by
    intro c; apply Subtype.ext
    exact H₂.hmin c.1
  have hfwd_iso : cycleFwd P₁ P₂ H₁.isoRep = H₂.isoRep := by
    apply Subtype.ext
    exact H₂.hmin_iso
  by_cases hsame : cycleRepOf q₁ x = cycleRepOf q₁ y
  · have hPsame : cycleRepOf P₁ (emb x) = cycleRepOf P₁ (emb y) := by
      rw [← H₁.baseRep_cycleRepOf x, ← H₁.baseRep_cycleRepOf y, hsame]
    have hss_q := permSwapEdge_sameSaddle_split q₁ q₂ x y hxy hq hsame
      (cycleRepOf q₁ x) (cycleRepOf q₂ x) (cycleRepOf q₂ y) rfl (Or.inl ⟨rfl, rfl⟩)
    have hss_P := permSwapEdge_sameSaddle_split P₁ P₂
      (emb x) (emb y) hXY hP hPsame
      (H₁.baseRep (cycleRepOf q₁ x))
      (H₂.baseRep (cycleRepOf q₂ x)) (H₂.baseRep (cycleRepOf q₂ y))
      (H₁.baseRep_cycleRepOf x)
      (Or.inl ⟨H₂.baseRep_cycleRepOf x, H₂.baseRep_cycleRepOf y⟩)
    rw [hss_q.eval_eq h t, hss_P.eval_eq h t]
    funext τ
    dsimp only [PlanarSaddleEdge.eval, SameBasePlusBigon.stateBackEquiv_apply,
      multiCircleSplit_apply, boolSum]
    have hiso_lift : ∀ b_in : Bool,
        liftSplitState (cycleFwd P₁ P₂)
          (H₁.baseRep (cycleRepOf q₁ x)) τ b_in H₁.isoRep = τ H₂.isoRep := by
      intro b_in
      unfold liftSplitState
      have hne : H₁.isoRep ≠ H₁.baseRep (cycleRepOf q₁ x) := (H₁.baseRep_ne_isoRep _).symm
      simp only [hne, ↓reduceIte, hfwd_iso]
    have hst : ∀ b_in : Bool,
        (fun c => liftSplitState (cycleFwd P₁ P₂)
          (H₁.baseRep (cycleRepOf q₁ x)) τ b_in (H₁.baseRep c)) =
        liftSplitState (cycleFwd q₁ q₂) (cycleRepOf q₁ x)
          (fun c' => τ (H₂.baseRep c')) b_in := by
      intro b_in; funext c
      unfold liftSplitState
      by_cases hc : c = cycleRepOf q₁ x
      · subst hc; simp
      · have hneP : H₁.baseRep c ≠ H₁.baseRep (cycleRepOf q₁ x) :=
          fun h => hc (H₁.baseRep_inj h)
        simp [hc, hneP, hfwd_all c]
    simp only [hiso_lift, hst]
  · have hPne : cycleRepOf P₁ (emb x) ≠ cycleRepOf P₁ (emb y) := by
      rw [← H₁.baseRep_cycleRepOf x, ← H₁.baseRep_cycleRepOf y]
      exact fun h => hsame (H₁.baseRep_inj h)
    have hss_P := permSwapEdge_sameSaddle_merge P₁ P₂
      (emb x) (emb y) hXY hP hPne
      (H₁.baseRep (cycleRepOf q₁ x)) (H₁.baseRep (cycleRepOf q₁ y))
      (H₂.baseRep (cycleRepOf q₂ x))
      (Or.inl ⟨H₁.baseRep_cycleRepOf x, H₁.baseRep_cycleRepOf y⟩)
      (H₂.baseRep_cycleRepOf x)
    rw [permSwapEdge_eq_merge q₁ q₂ x y hxy hq hsame, hss_P.eval_eq h t]
    funext τ
    dsimp only [PlanarSaddleEdge.eval, SameBasePlusBigon.stateBackEquiv_apply,
      multiCircleMerge_apply, boolSum]
    have hiso_lift : ∀ b₁ b₂ : Bool,
        liftMergeState (cycleFwd P₁ P₂)
          (H₁.baseRep (cycleRepOf q₁ x)) (H₁.baseRep (cycleRepOf q₁ y))
          τ b₁ b₂ H₁.isoRep = τ H₂.isoRep := by
      intro b₁ b₂
      unfold liftMergeState
      have hne1 : H₁.isoRep ≠ H₁.baseRep (cycleRepOf q₁ x) := (H₁.baseRep_ne_isoRep _).symm
      have hne2 : H₁.isoRep ≠ H₁.baseRep (cycleRepOf q₁ y) := (H₁.baseRep_ne_isoRep _).symm
      simp only [hne1, hne2, ↓reduceIte, hfwd_iso]
    have hst : ∀ b₁ b₂ : Bool,
        (fun c => liftMergeState (cycleFwd P₁ P₂)
          (H₁.baseRep (cycleRepOf q₁ x)) (H₁.baseRep (cycleRepOf q₁ y))
          τ b₁ b₂ (H₁.baseRep c)) =
        liftMergeState (cycleFwd q₁ q₂) (cycleRepOf q₁ x) (cycleRepOf q₁ y)
          (fun c' => τ (H₂.baseRep c')) b₁ b₂ := by
      intro b₁ b₂; funext c
      unfold liftMergeState
      by_cases hc1 : c = cycleRepOf q₁ x
      · subst hc1; simp
      · have hne1 : H₁.baseRep c ≠ H₁.baseRep (cycleRepOf q₁ x) :=
          fun h => hc1 (H₁.baseRep_inj h)
        by_cases hc2 : c = cycleRepOf q₁ y
        · subst hc2; simp [hc1, hne1]
        · have hne2 : H₁.baseRep c ≠ H₁.baseRep (cycleRepOf q₁ y) :=
            fun h => hc2 (H₁.baseRep_inj h)
          simp [hc1, hc2, hne1, hne2, hfwd_all c]
    simp only [hiso_lift, hst]

/-- **Universal Bigon-Merge Intertwining (`sameBasePlusBigon_intertwines_bigonMerge`)**. -/
theorem sameBasePlusBigon_intertwines_bigonMerge {R : Type u} [CommRing R] (h t : R)
    {m M : ℕ} {emb : Fin m → Fin M} {u_iso : Fin M}
    {q : Equiv.Perm (Fin m)} {P_iso P_sub : Equiv.Perm (Fin M)}
    (H_iso : SameBasePlusBigon emb u_iso q P_iso)
    (H_sub : SameBaseCycles emb q P_sub)
    (d₀ : Fin m) (X Y : Fin M) (hXY : X ≠ Y) (hP : P_sub = P_iso * Equiv.swap X Y)
    (hp_iso : (cycleRepOf P_iso X = H_iso.baseRep (cycleRepOf q d₀) ∧
               cycleRepOf P_iso Y = H_iso.isoRep) ∨
              (cycleRepOf P_iso X = H_iso.isoRep ∧
               cycleRepOf P_iso Y = H_iso.baseRep (cycleRepOf q d₀)))
    (hp_sub : cycleRepOf P_sub X = H_sub.baseRep (cycleRepOf q d₀))
    (φ : ULift.{u} (Fin 2) → MultiCircleState R (CycleRep q)) :
    (permSwapValidSaddle P_iso P_sub X Y hXY hP).toPlanarSaddleEdge.eval h t
        (H_iso.stateBackEquiv R φ) =
      H_sub.stateBackEquiv R
        (φ (ULift.up 0) +
          circleFrobeniusMul h t (cycleRepOf q d₀) ⟨0, 1⟩ (φ (ULift.up 1))) := by
  have hPne : cycleRepOf P_iso X ≠ cycleRepOf P_iso Y := by
    rcases hp_iso with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact H_iso.baseRep_ne_isoRep (cycleRepOf q d₀)
    · rw [h1, h2]; exact (H_iso.baseRep_ne_isoRep (cycleRepOf q d₀)).symm
  have hpair :
      (H_iso.baseRep (cycleRepOf q d₀) = cycleRepOf P_iso X ∧
       H_iso.isoRep = cycleRepOf P_iso Y) ∨
      (H_iso.baseRep (cycleRepOf q d₀) = cycleRepOf P_iso Y ∧
       H_iso.isoRep = cycleRepOf P_iso X) := by
    rcases hp_iso with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  have hss := permSwapEdge_sameSaddle_merge P_iso P_sub X Y hXY hP hPne
    (H_iso.baseRep (cycleRepOf q d₀)) H_iso.isoRep
    (H_sub.baseRep (cycleRepOf q d₀)) hpair hp_sub.symm
  rw [hss.eval_eq h t]
  have hfwd_base : ∀ c : CycleRep q,
      cycleFwd P_iso P_sub (H_iso.baseRep c) = H_sub.baseRep c := by
    intro c; apply Subtype.ext
    change cycleMin P_sub (emb c.1) = emb c.1
    rw [H_sub.hmin, c.2]
  funext τ
  dsimp only [PlanarSaddleEdge.eval, SameBasePlusBigon.stateBackEquiv_apply,
    SameBaseCycles.stateBackEquiv_apply, Pi.add_apply,
    multiCircleMerge_apply, circleFrobeniusMul_apply, boolSum]
  have hiso : ∀ b₁ b₂ : Bool,
      liftMergeState (cycleFwd P_iso P_sub) (H_iso.baseRep (cycleRepOf q d₀))
        H_iso.isoRep τ b₁ b₂ H_iso.isoRep = b₂ := by
    intro b₁ b₂
    unfold liftMergeState
    have hne : H_iso.isoRep ≠ H_iso.baseRep (cycleRepOf q d₀) :=
      (H_iso.baseRep_ne_isoRep _).symm
    simp only [hne, ↓reduceIte]
  have hst : ∀ b₁ b₂ : Bool,
      (fun c => liftMergeState (cycleFwd P_iso P_sub)
        (H_iso.baseRep (cycleRepOf q d₀)) H_iso.isoRep
        τ b₁ b₂ (H_iso.baseRep c)) =
      Function.update (fun c => τ (H_sub.baseRep c)) (cycleRepOf q d₀) b₁ := by
    intro b₁ b₂; funext c
    unfold liftMergeState
    by_cases hc : c = cycleRepOf q d₀
    · subst hc; simp
    · have hne1 : H_iso.baseRep c ≠ H_iso.baseRep (cycleRepOf q d₀) :=
        fun h => hc (H_iso.baseRep_inj h)
      have hne2 : H_iso.baseRep c ≠ H_iso.isoRep := H_iso.baseRep_ne_isoRep c
      simp [hc, hne1, hne2, hfwd_base c]
  have hupd_self :=
    Function.update_eq_self (cycleRepOf q d₀) (fun c => τ (H_sub.baseRep c))
  simp only [hiso, hst]
  cases hτ : τ (H_sub.baseRep (cycleRepOf q d₀))
  · have hupd_f :
        Function.update (fun c => τ (H_sub.baseRep c)) (cycleRepOf q d₀) false =
          (fun c => τ (H_sub.baseRep c)) := hτ ▸ hupd_self
    simp only [frobeniusMulCoeff, frobeniusActCoeff, Bool.false_eq_true, ↓reduceIte, hupd_f]
    ring
  · have hupd_t :
        Function.update (fun c => τ (H_sub.baseRep c)) (cycleRepOf q d₀) true =
          (fun c => τ (H_sub.baseRep c)) := hτ ▸ hupd_self
    simp only [frobeniusMulCoeff, frobeniusActCoeff, Bool.false_eq_true, ↓reduceIte, hupd_t]
    ring

/-- **Universal Bigon-Split Intertwining (`sameBasePlusBigon_intertwines_bigonSplit`)**. -/
theorem sameBasePlusBigon_intertwines_bigonSplit {R : Type u} [CommRing R] (h t : R)
    {m M : ℕ} {emb : Fin m → Fin M} {u_iso : Fin M}
    {q : Equiv.Perm (Fin m)} {P_sub P_iso : Equiv.Perm (Fin M)}
    (H_sub : SameBaseCycles emb q P_sub)
    (H_iso : SameBasePlusBigon emb u_iso q P_iso)
    (d₀ : Fin m) (X Y : Fin M) (hXY : X ≠ Y) (hP : P_iso = P_sub * Equiv.swap X Y)
    (hp_subX : cycleRepOf P_sub X = H_sub.baseRep (cycleRepOf q d₀))
    (hp_subY : cycleRepOf P_sub Y = H_sub.baseRep (cycleRepOf q d₀))
    (hp_iso : (cycleRepOf P_iso X = H_iso.baseRep (cycleRepOf q d₀) ∧
               cycleRepOf P_iso Y = H_iso.isoRep) ∨
              (cycleRepOf P_iso X = H_iso.isoRep ∧
               cycleRepOf P_iso Y = H_iso.baseRep (cycleRepOf q d₀)))
    (g : MultiCircleState R (CycleRep q)) :
    (permSwapValidSaddle P_sub P_iso X Y hXY hP).toPlanarSaddleEdge.eval h t
        (H_sub.stateBackEquiv R g) =
      H_iso.stateBackEquiv R
        (fun idx =>
          if idx.down = 0 then
            circleFrobeniusMul h t (cycleRepOf q d₀) ⟨-h, 1⟩ g
          else g) := by
  have hPsame : cycleRepOf P_sub X = cycleRepOf P_sub Y := hp_subX.trans hp_subY.symm
  have hpair :
      (H_iso.baseRep (cycleRepOf q d₀) = cycleRepOf P_iso X ∧
       H_iso.isoRep = cycleRepOf P_iso Y) ∨
      (H_iso.baseRep (cycleRepOf q d₀) = cycleRepOf P_iso Y ∧
       H_iso.isoRep = cycleRepOf P_iso X) := by
    rcases hp_iso with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  have hss := permSwapEdge_sameSaddle_split P_sub P_iso X Y hXY hP hPsame
    (H_sub.baseRep (cycleRepOf q d₀))
    (H_iso.baseRep (cycleRepOf q d₀)) H_iso.isoRep hp_subX.symm hpair
  rw [hss.eval_eq h t]
  have hfwd_base : ∀ c : CycleRep q,
      cycleFwd P_sub P_iso (H_sub.baseRep c) = H_iso.baseRep c := by
    intro c; apply Subtype.ext
    change cycleMin P_iso (emb c.1) = emb c.1
    rw [H_iso.hmin, c.2]
  funext τ
  dsimp only [PlanarSaddleEdge.eval, SameBasePlusBigon.stateBackEquiv_apply,
    SameBaseCycles.stateBackEquiv_apply,
    multiCircleSplit_apply, boolSum]
  have hst : ∀ b_in : Bool,
      (fun c => liftSplitState (cycleFwd P_sub P_iso)
        (H_sub.baseRep (cycleRepOf q d₀)) τ b_in (H_sub.baseRep c)) =
      Function.update (fun c => τ (H_iso.baseRep c)) (cycleRepOf q d₀) b_in := by
    intro b_in; funext c
    unfold liftSplitState
    by_cases hc : c = cycleRepOf q d₀
    · subst hc; simp
    · have hne : H_sub.baseRep c ≠ H_sub.baseRep (cycleRepOf q d₀) :=
        fun h => hc (H_sub.baseRep_inj h)
      simp [hc, hne, hfwd_base c]
  have hupd_self :=
    Function.update_eq_self (cycleRepOf q d₀) (fun c => τ (H_iso.baseRep c))
  simp only [hst]
  cases hiso : τ H_iso.isoRep <;> cases hbase : τ (H_iso.baseRep (cycleRepOf q d₀))
  · simp only [Bool.false_eq_true, ↓reduceIte, circleFrobeniusMul_apply, boolSum,
      hbase, frobeniusComulCoeff, frobeniusActCoeff]
    ring
  · simp only [Bool.false_eq_true, ↓reduceIte, circleFrobeniusMul_apply, boolSum,
      hbase, frobeniusComulCoeff, frobeniusActCoeff]
    ring
  · have hupd_f :
        Function.update (fun c => τ (H_iso.baseRep c)) (cycleRepOf q d₀) false =
          (fun c => τ (H_iso.baseRep c)) := hbase ▸ hupd_self
    dsimp only [frobeniusComulCoeff]
    change 1 * g (Function.update (fun c => τ (H_iso.baseRep c)) (cycleRepOf q d₀) false) +
        0 * g (Function.update (fun c => τ (H_iso.baseRep c)) (cycleRepOf q d₀) true) =
      g (fun c => τ (H_iso.baseRep c))
    rw [hupd_f]; ring
  · have hupd_t :
        Function.update (fun c => τ (H_iso.baseRep c)) (cycleRepOf q d₀) true =
          (fun c => τ (H_iso.baseRep c)) := hbase ▸ hupd_self
    dsimp only [frobeniusComulCoeff]
    change 0 * g (Function.update (fun c => τ (H_iso.baseRep c)) (cycleRepOf q d₀) false) +
        1 * g (Function.update (fun c => τ (H_iso.baseRep c)) (cycleRepOf q d₀) true) =
      g (fun c => τ (H_iso.baseRep c))
    rw [hupd_t]; ring

/-! ### Diagram Operations (`addIsolatedCircle`, `subdivideDart`, `saddleSwap`) & `NatChainIso`s -/

/-- Dart `d₀ : Fin m` does not appear as `dartA i` or `dartB i` at any crossing `i : Fin n` of `D`. -/
def IsCrossingFreeDart {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) : Prop :=
  ∀ i : Fin n, D.dartA i ≠ d₀ ∧ D.dartB i ≠ d₀

/-- Adjoin one disjoint crossing-free 1-dart circle `{Fin.last m}` to `D`. -/
def CheckerboardLinkDiagram.addIsolatedCircle {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) : CheckerboardLinkDiagram n (m + 1) where
  basePerm := liftFinPerm D.basePerm
  dartA i := (D.dartA i).castSucc
  dartB i := (D.dartB i).castSucc
  dart_ne i h := D.dart_ne i (Fin.castSucc_inj.mp h)
  disjoint_crossings hij := by
    obtain ⟨h1, h2, h3, h4⟩ := D.disjoint_crossings hij
    exact ⟨Fin.castSucc_inj.not.mpr h1, Fin.castSucc_inj.not.mpr h2,
           Fin.castSucc_inj.not.mpr h3, Fin.castSucc_inj.not.mpr h4⟩

/-- Subdivide dart `d₀ : Fin m` of `D` by inserting new dart `Fin.last m` immediately after `d₀`. -/
def CheckerboardLinkDiagram.subdivideDart {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) : CheckerboardLinkDiagram n (m + 1) where
  basePerm := subdividePerm D.basePerm d₀
  dartA i := (D.dartA i).castSucc
  dartB i := (D.dartB i).castSucc
  dart_ne i h := D.dart_ne i (Fin.castSucc_inj.mp h)
  disjoint_crossings hij := by
    obtain ⟨h1, h2, h3, h4⟩ := D.disjoint_crossings hij
    exact ⟨Fin.castSucc_inj.not.mpr h1, Fin.castSucc_inj.not.mpr h2,
           Fin.castSucc_inj.not.mpr h3, Fin.castSucc_inj.not.mpr h4⟩

/-- Modify `D.basePerm` by right-multiplying by `Equiv.swap a b` on two darts `a, b : Fin m`. -/
def CheckerboardLinkDiagram.saddleSwap {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) : CheckerboardLinkDiagram n m where
  basePerm := D.basePerm * Equiv.swap a b
  dartA := D.dartA
  dartB := D.dartB
  dart_ne := D.dart_ne
  disjoint_crossings := D.disjoint_crossings

theorem CheckerboardLinkDiagram.saddleSwap_comm {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b : Fin m) :
    D.saddleSwap a b = D.saddleSwap b a := by
  unfold CheckerboardLinkDiagram.saddleSwap
  rw [Equiv.swap_comm]

/-- `Eq.rec`-free congruence `NatChainIso` along `hD : D₁ = D₂` whose `equiv k` acts pointwise via
`castPermState` (so `equiv` reduces definitionally on `stateBackEquiv` by proof irrelevance). -/
def diagramCongrIso {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    {D₁ D₂ : CheckerboardLinkDiagram n m} (hD : D₁ = D₂) :
    NatChainIso (D₁.toNatCochainComplex R h t) (D₂.toNatCochainComplex R h t) where
  equiv k :=
    { toFun := fun f v =>
        castPermState (congrArg (fun E => smoothedPerm E v.1) hD) (f v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g v =>
        castPermState (congrArg (fun E => smoothedPerm E v.1) hD.symm) (g v)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  comm k := by
    subst hD
    apply LinearMap.ext; intro _; rfl

theorem IsCrossingFreeDart.castSucc_addIsolatedCircle {n m : ℕ}
    {D : CheckerboardLinkDiagram n m} {d : Fin m} (hd : IsCrossingFreeDart D d) :
    IsCrossingFreeDart D.addIsolatedCircle d.castSucc :=
  fun i => ⟨Fin.castSucc_inj.not.mpr (hd i).1, Fin.castSucc_inj.not.mpr (hd i).2⟩

theorem IsCrossingFreeDart.last_addIsolatedCircle {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) :
    IsCrossingFreeDart D.addIsolatedCircle (Fin.last m) :=
  fun _ => ⟨Fin.castSucc_ne_last _, Fin.castSucc_ne_last _⟩

theorem IsCrossingFreeDart.castSucc_subdivideDart {n m : ℕ}
    {D : CheckerboardLinkDiagram n m} {d : Fin m} (d₀ : Fin m) (hd : IsCrossingFreeDart D d) :
    IsCrossingFreeDart (D.subdivideDart d₀) d.castSucc :=
  fun i => ⟨Fin.castSucc_inj.not.mpr (hd i).1, Fin.castSucc_inj.not.mpr (hd i).2⟩

theorem IsCrossingFreeDart.last_subdivideDart {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) :
    IsCrossingFreeDart (D.subdivideDart d₀) (Fin.last m) :=
  fun _ => ⟨Fin.castSucc_ne_last _, Fin.castSucc_ne_last _⟩

theorem IsCrossingFreeDart.saddleSwap {n m : ℕ}
    {D : CheckerboardLinkDiagram n m} {d : Fin m} (a b : Fin m) (hd : IsCrossingFreeDart D d) :
    IsCrossingFreeDart (D.saddleSwap a b) d := hd

theorem smoothedPerm_addIsolatedCircle {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (v : CubeVertex n) :
    smoothedPerm D.addIsolatedCircle v = liftFinPerm (smoothedPerm D v) := by
  unfold smoothedPerm
  rw [liftFinPerm_mul, liftFinPerm_list_prod, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  dsimp only [Function.comp_apply, crossingFactor, CheckerboardLinkDiagram.addIsolatedCircle]
  split_ifs
  · exact (liftFinPerm_swap (D.dartA i) (D.dartB i)).symm
  · exact (liftFinPerm_one m).symm

private theorem list_prod_comm_disjoint_swap {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (v : CubeVertex n) (da db : Fin m)
    (hdisj : ∀ i : Fin n, D.dartA i ≠ da ∧ D.dartA i ≠ db ∧ D.dartB i ≠ da ∧ D.dartB i ≠ db) :
    ∀ (l : List (Fin n)),
      Equiv.swap da db * (l.map (crossingFactor D v)).prod =
        (l.map (crossingFactor D v)).prod * Equiv.swap da db
  | [] => by simp
  | hd :: tl => by
      simp only [List.map_cons, List.prod_cons]
      have hhd : Equiv.swap da db * crossingFactor D v hd =
          crossingFactor D v hd * Equiv.swap da db := by
        unfold crossingFactor
        split_ifs
        · obtain ⟨h1, h2, h3, h4⟩ := hdisj hd
          exact (disjoint_swap_comm h1 h2 h3 h4).symm
        · simp
      rw [← mul_assoc, hhd, mul_assoc, list_prod_comm_disjoint_swap D v da db hdisj tl, ← mul_assoc]

theorem smoothedPerm_subdivideDart {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀)
    (v : CubeVertex n) :
    smoothedPerm (D.subdivideDart d₀) v = subdividePerm (smoothedPerm D v) d₀ := by
  have hcf : (List.finRange n).map (crossingFactor (D.subdivideDart d₀) v) =
      (List.finRange n).map (crossingFactor D.addIsolatedCircle v) := rfl
  have hdisj : ∀ i : Fin n,
      D.addIsolatedCircle.dartA i ≠ d₀.castSucc ∧
      D.addIsolatedCircle.dartA i ≠ Fin.last m ∧
      D.addIsolatedCircle.dartB i ≠ d₀.castSucc ∧
      D.addIsolatedCircle.dartB i ≠ Fin.last m := fun i =>
    ⟨Fin.castSucc_inj.not.mpr (hd₀ i).1, Fin.castSucc_ne_last _,
     Fin.castSucc_inj.not.mpr (hd₀ i).2, Fin.castSucc_ne_last _⟩
  calc
    smoothedPerm (D.subdivideDart d₀) v
        = liftFinPerm D.basePerm * Equiv.swap d₀.castSucc (Fin.last m) *
            ((List.finRange n).map (crossingFactor D.addIsolatedCircle v)).prod := by
          unfold smoothedPerm; rw [hcf]; rfl
    _ = liftFinPerm D.basePerm *
          (((List.finRange n).map (crossingFactor D.addIsolatedCircle v)).prod *
            Equiv.swap d₀.castSucc (Fin.last m)) := by
          rw [mul_assoc, list_prod_comm_disjoint_swap D.addIsolatedCircle v
            d₀.castSucc (Fin.last m) hdisj]
    _ = smoothedPerm D.addIsolatedCircle v * Equiv.swap d₀.castSucc (Fin.last m) := by
          rw [← mul_assoc]; rfl
    _ = subdividePerm (smoothedPerm D v) d₀ := by
          rw [smoothedPerm_addIsolatedCircle]; rfl

theorem smoothedPerm_saddleSwap {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (a b : Fin m)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (v : CubeVertex n) :
    smoothedPerm (D.saddleSwap a b) v = smoothedPerm D v * Equiv.swap a b := by
  have hcf : (List.finRange n).map (crossingFactor (D.saddleSwap a b) v) =
      (List.finRange n).map (crossingFactor D v) := rfl
  have hdisj : ∀ i : Fin n,
      D.dartA i ≠ a ∧ D.dartA i ≠ b ∧ D.dartB i ≠ a ∧ D.dartB i ≠ b :=
    fun i => ⟨(ha i).1, (hb i).1, (ha i).2, (hb i).2⟩
  unfold smoothedPerm
  rw [hcf]
  change D.basePerm * Equiv.swap a b * ((List.finRange n).map (crossingFactor D v)).prod =
    D.basePerm * ((List.finRange n).map (crossingFactor D v)).prod * Equiv.swap a b
  rw [mul_assoc, list_prod_comm_disjoint_swap D v a b hdisj, ← mul_assoc]

/-- `SameBaseCycles` witness at every vertex `v : CubeVertex n` of `D.subdivideDart d₀`. -/
theorem sameBaseCycles_subdivideDart {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀)
    (v : CubeVertex n) :
    SameBaseCycles Fin.castSucc (smoothedPerm D v) (smoothedPerm (D.subdivideDart d₀) v) :=
  ((SameBaseCycles.refl (smoothedPerm D v)).subdivide d₀).ofEq
    (smoothedPerm_subdivideDart D d₀ hd₀ v).symm

/-- `SameBasePlusBigon` witness at every vertex `v : CubeVertex n` of `D.addIsolatedCircle`. -/
theorem sameBasePlusBigon_addIsolatedCircle {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (v : CubeVertex n) :
    SameBasePlusBigon Fin.castSucc (Fin.last m)
      (smoothedPerm D v) (smoothedPerm D.addIsolatedCircle v) :=
  (SameBasePlusBigon.ofLift (smoothedPerm D v)).ofEq
    (smoothedPerm_addIsolatedCircle D v).symm

/-- **Strict `NatChainIso` from `D.toNatCochainComplex` to `(D.subdivideDart d₀).toNatCochainComplex`**
for any crossing-free dart `d₀ : Fin m` (`toFun` is vertexwise `stateBackEquiv`). -/
def subdivideDart_natChainIso_inv {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    NatChainIso (D.toNatCochainComplex R h t)
                ((D.subdivideDart d₀).toNatCochainComplex R h t) where
  equiv k :=
    { toFun := fun g v =>
        (sameBaseCycles_subdivideDart D d₀ hd₀ v.1).stateBackEquiv R (g v)
      map_add' := fun _ _ => by funext v; rfl
      map_smul' := fun _ _ => by funext v; rfl
      invFun := fun f v =>
        ((sameBaseCycles_subdivideDart D d₀ hd₀ v.1).stateBackEquiv R).symm (f v)
      left_inv := fun g => by
        funext v
        exact ((sameBaseCycles_subdivideDart D d₀ hd₀ v.1).stateBackEquiv R).symm_apply_apply (g v)
      right_inv := fun f => by
        funext v
        exact ((sameBaseCycles_subdivideDart D d₀ hd₀ v.1).stateBackEquiv R).apply_symm_apply (f v) }
  comm k := by
    refine LinearMap.ext (fun g => funext (fun w => ?_))
    let g' : DiagramDegObj R D k := g
    let Hw := sameBaseCycles_subdivideDart D d₀ hd₀ w.1
    change (((D.subdivideDart d₀).toNatCochainComplex R h t).d k
        (fun v => (sameBaseCycles_subdivideDart D d₀ hd₀ v.1).stateBackEquiv R (g' v)) w :
        MultiCircleState R (CycleRep (smoothedPerm (D.subdivideDart d₀) w.1))) =
      Hw.stateBackEquiv R (((D.toNatCochainComplex R h t).d k g') w)
    rw [diagramToNatComplex_d_apply, diagramToNatComplex_d_apply, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hwi : w.1 i = true
    · simp only [hwi, ↓reduceDIte, map_smul]
      congr 1
      have hvw : cubeWeight (Function.update w.1 i false) = k := by
        have h1 := cubeWeight_update_false_add_one w.1 i hwi
        omega
      simp only [hvw, ↓reduceDIte]
      let Hv := sameBaseCycles_subdivideDart D d₀ hd₀ (Function.update w.1 i false)
      exact sameBaseCycles_intertwines_permSwap h t Hv Hw
        (D.dartA i) (D.dartB i) (D.dart_ne i)
        (smoothedPerm_step D w.1 i hwi)
        ((D.dartA i).castSucc) ((D.dartB i).castSucc) ((D.subdivideDart d₀).dart_ne i)
        (smoothedPerm_step (D.subdivideDart d₀) w.1 i hwi)
        (Or.inl ⟨(Hv.baseRep_cycleRepOf (D.dartA i)).symm,
                 (Hv.baseRep_cycleRepOf (D.dartB i)).symm⟩)
        (Or.inl ⟨(Hw.baseRep_cycleRepOf (D.dartA i)).symm,
                 (Hw.baseRep_cycleRepOf (D.dartB i)).symm⟩)
        (g' ⟨Function.update w.1 i false, hvw⟩)
    · simp only [hwi, Bool.false_eq_true, ↓reduceDIte, map_zero]; rfl

/-- Strict `NatChainIso` `(D.subdivideDart d₀).toNatCochainComplex ≅ D.toNatCochainComplex`. -/
def subdivideDart_natChainIso {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    NatChainIso ((D.subdivideDart d₀).toNatCochainComplex R h t)
                (D.toNatCochainComplex R h t) :=
  (subdivideDart_natChainIso_inv R h t D d₀ hd₀).symm

/-- **Strict Delooping `NatChainIso` from `D ⊗ A` to `D.addIsolatedCircle`**
(`toFun` is vertexwise `SameBasePlusBigon.stateBackEquiv`). -/
def addIsolatedCircle_natChainIso_inv {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) :
    NatChainIso
      (indexedTensorNatComplex (ULift.{u} (Fin 2)) (D.toNatCochainComplex R h t))
      (D.addIsolatedCircle.toNatCochainComplex R h t) where
  equiv k :=
    { toFun := fun φ v =>
        (sameBasePlusBigon_addIsolatedCircle D v.1).stateBackEquiv R (fun idx => φ idx v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f idx v =>
        ((sameBasePlusBigon_addIsolatedCircle D v.1).stateBackEquiv R).symm (f v) idx
      left_inv := fun φ => by
        funext idx v
        exact congrFun
          (((sameBasePlusBigon_addIsolatedCircle D v.1).stateBackEquiv R).symm_apply_apply
            (fun j => φ j v)) idx
      right_inv := fun f => by
        funext v
        exact ((sameBasePlusBigon_addIsolatedCircle D v.1).stateBackEquiv R).apply_symm_apply (f v) }
  comm k := by
    refine LinearMap.ext (fun φ => funext (fun w => ?_))
    let φ' : ULift.{u} (Fin 2) → DiagramDegObj R D k := φ
    let Hw := sameBasePlusBigon_addIsolatedCircle D w.1
    change ((D.addIsolatedCircle.toNatCochainComplex R h t).d k
        (fun v => (sameBasePlusBigon_addIsolatedCircle D v.1).stateBackEquiv R
          (fun idx => φ' idx v)) w :
        MultiCircleState R (CycleRep (smoothedPerm D.addIsolatedCircle w.1))) =
      Hw.stateBackEquiv R (fun idx => ((D.toNatCochainComplex R h t).d k (φ' idx)) w)
    rw [diagramToNatComplex_d_apply]
    let edgeTerm : Fin n → ULift.{u} (Fin 2) →
        MultiCircleState R (CycleRep (smoothedPerm D w.1)) := fun i idx =>
      if hwi : w.1 i = true then
        koszulEdgeSign R (Function.update w.1 i false) i •
          (permSwapValidSaddle
            (smoothedPerm D (Function.update w.1 i false)) (smoothedPerm D w.1)
            (D.dartA i) (D.dartB i) (D.dart_ne i)
            (smoothedPerm_step D w.1 i hwi)).toPlanarSaddleEdge.eval h t
            (if hv : cubeWeight (Function.update w.1 i false) = k then
              φ' idx ⟨Function.update w.1 i false, hv⟩
            else 0)
      else 0
    have hrhs_sum :
        Hw.stateBackEquiv R (fun idx => ((D.toNatCochainComplex R h t).d k (φ' idx)) w) =
          ∑ i : Fin n, Hw.stateBackEquiv R (edgeTerm i) := by
      funext τ
      simp only [SameBasePlusBigon.stateBackEquiv_apply, diagramToNatComplex_d_apply,
        Finset.sum_apply, edgeTerm]
    rw [hrhs_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [edgeTerm]
    by_cases hwi : w.1 i = true
    · simp only [hwi, ↓reduceDIte]
      have hsmul : ∀ (r : R) (ψ : ULift.{u} (Fin 2) →
            MultiCircleState R (CycleRep (smoothedPerm D w.1))),
          Hw.stateBackEquiv R (fun idx => r • ψ idx) = r • Hw.stateBackEquiv R ψ :=
        fun r ψ => (Hw.stateBackEquiv R).map_smul r ψ
      rw [hsmul]
      congr 1
      have hvw : cubeWeight (Function.update w.1 i false) = k := by
        have h1 := cubeWeight_update_false_add_one w.1 i hwi
        omega
      simp only [hvw, ↓reduceDIte]
      let u₀ : { v : CubeVertex n // cubeWeight v = k } := ⟨Function.update w.1 i false, hvw⟩
      let Hv := sameBasePlusBigon_addIsolatedCircle D u₀.1
      exact sameBasePlusBigon_intertwines_spectator_permSwap h t Hv Hw
        (D.dartA i) (D.dartB i) (D.dart_ne i)
        (smoothedPerm_step D w.1 i hwi)
        (D.addIsolatedCircle.dart_ne i)
        (smoothedPerm_step D.addIsolatedCircle w.1 i hwi)
        (fun idx => φ' idx u₀)
    · have hzero : (fun _ : ULift.{u} (Fin 2) =>
          (0 : MultiCircleState R (CycleRep (smoothedPerm D w.1)))) = 0 := rfl
      simp only [hwi, Bool.false_eq_true, ↓reduceDIte, hzero, map_zero]
      rfl

/-- Strict delooping `NatChainIso` `D.addIsolatedCircle ≅ D ⊗ A`. -/
def addIsolatedCircle_natChainIso {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) :
    NatChainIso
      (D.addIsolatedCircle.toNatCochainComplex R h t)
      (indexedTensorNatComplex (ULift.{u} (Fin 2)) (D.toNatCochainComplex R h t)) :=
  (addIsolatedCircle_natChainIso_inv R h t D).symm

end BasepointActionAndCycleIntertwiners

/-! ## Section 3: General `(n + 1)`-Crossing Reidemeister Move I (`r1RightCurl` & `r1LeftCurl`) -/

section ReidemeisterMoveOne

/-- General `(n + 1)`-crossing **Reidemeister-I right curl** on crossing-free dart `d₀ : Fin m`:
`0`-smoothing is `D.addIsolatedCircle` and `1`-smoothing is `D.subdivideDart d₀`. -/
def CheckerboardLinkDiagram.r1RightCurl {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    CheckerboardLinkDiagram (n + 1) (m + 1) where
  basePerm := liftFinPerm D.basePerm
  dartA := Fin.lastCases d₀.castSucc (fun i => (D.dartA i).castSucc)
  dartB := Fin.lastCases (Fin.last m) (fun i => (D.dartB i).castSucc)
  dart_ne i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]; exact Fin.castSucc_ne_last d₀
    · simp only [Fin.lastCases_castSucc]; exact Fin.castSucc_inj.not.mpr (D.dart_ne j)
  disjoint_crossings {i j} hij := by
    revert hij
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro hij; exact absurd rfl hij
      · intro _
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact ⟨Ne.symm (Fin.castSucc_inj.not.mpr (hd₀ j').1),
               Ne.symm (Fin.castSucc_inj.not.mpr (hd₀ j').2),
               (Fin.castSucc_ne_last _).symm, (Fin.castSucc_ne_last _).symm⟩
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact ⟨Fin.castSucc_inj.not.mpr (hd₀ i').1, Fin.castSucc_ne_last _,
               Fin.castSucc_inj.not.mpr (hd₀ i').2, Fin.castSucc_ne_last _⟩
      · intro hij
        simp only [Fin.lastCases_castSucc]
        obtain ⟨h1, h2, h3, h4⟩ := D.disjoint_crossings (fun h => hij (congrArg Fin.castSucc h))
        exact ⟨Fin.castSucc_inj.not.mpr h1, Fin.castSucc_inj.not.mpr h2,
               Fin.castSucc_inj.not.mpr h3, Fin.castSucc_inj.not.mpr h4⟩

@[simp]
theorem r1RightCurl_resolveLast_false {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    (D.r1RightCurl d₀ hd₀).resolveLast false = D.addIsolatedCircle := by
  unfold CheckerboardLinkDiagram.resolveLast CheckerboardLinkDiagram.r1RightCurl
    CheckerboardLinkDiagram.addIsolatedCircle
  simp

@[simp]
theorem r1RightCurl_resolveLast_true {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    (D.r1RightCurl d₀ hd₀).resolveLast true = D.subdivideDart d₀ := by
  unfold CheckerboardLinkDiagram.resolveLast CheckerboardLinkDiagram.r1RightCurl
    CheckerboardLinkDiagram.subdivideDart subdividePerm
  simp

/-- General `(n + 1)`-crossing **Reidemeister-I left curl** on crossing-free dart `d₀ : Fin m`:
`0`-smoothing is `D.subdivideDart d₀` and `1`-smoothing is `D.addIsolatedCircle`. -/
def CheckerboardLinkDiagram.r1LeftCurl {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    CheckerboardLinkDiagram (n + 1) (m + 1) where
  basePerm := subdividePerm D.basePerm d₀
  dartA := (D.r1RightCurl d₀ hd₀).dartA
  dartB := (D.r1RightCurl d₀ hd₀).dartB
  dart_ne := (D.r1RightCurl d₀ hd₀).dart_ne
  disjoint_crossings := (D.r1RightCurl d₀ hd₀).disjoint_crossings

@[simp]
theorem r1LeftCurl_resolveLast_false {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    (D.r1LeftCurl d₀ hd₀).resolveLast false = D.subdivideDart d₀ := by
  unfold CheckerboardLinkDiagram.resolveLast CheckerboardLinkDiagram.r1LeftCurl
    CheckerboardLinkDiagram.r1RightCurl CheckerboardLinkDiagram.subdivideDart
  simp

@[simp]
theorem r1LeftCurl_resolveLast_true {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    (D.r1LeftCurl d₀ hd₀).resolveLast true = D.addIsolatedCircle := by
  unfold CheckerboardLinkDiagram.resolveLast CheckerboardLinkDiagram.r1LeftCurl
    CheckerboardLinkDiagram.r1RightCurl CheckerboardLinkDiagram.addIsolatedCircle subdividePerm
  simp [mul_assoc]

/-- Strong deformation retraction
`(D.r1RightCurl d₀ hd₀).toNatCochainComplex R h t → D.toNatCochainComplex R h t`. -/
def diagram_reidemeister1_right_sdr {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    NatStrongDR ((D.r1RightCurl d₀ hd₀).toNatCochainComplex R h t)
                (D.toNatCochainComplex R h t) := by
  let D₁ := D.r1RightCurl d₀ hd₀
  have h0 : D₁.resolveLast false = D.addIsolatedCircle := r1RightCurl_resolveLast_false D d₀ hd₀
  have h1 : D₁.resolveLast true = D.subdivideDart d₀ := r1RightCurl_resolveLast_true D d₀ hd₀
  let E₀ := (addIsolatedCircle_natChainIso_inv R h t D).trans (diagramCongrIso R h t h0.symm)
  let E₁ := (subdivideDart_natChainIso_inv R h t D d₀ hd₀).trans (diagramCongrIso R h t h1.symm)
  let αX := diagramDartMulEndo R h t D d₀ ⟨0, 1⟩
  have hcomm : ∀ k : ℕ,
      (E₁.equiv k).toLinearMap.comp ((outerCircleMergeNatMap αX).f k) =
        ((D₁.lastCrossingChainMap R h t).f k).comp (E₀.equiv k).toLinearMap := by
    intro k
    refine LinearMap.ext (fun φ => funext (fun u => ?_))
    let Hiso : SameBasePlusBigon Fin.castSucc (Fin.last m)
        (smoothedPerm D u.1) (smoothedPerm (D₁.resolveLast false) u.1) :=
      (sameBasePlusBigon_addIsolatedCircle D u.1).ofEq (by rw [h0])
    let Hsub : SameBaseCycles Fin.castSucc
        (smoothedPerm D u.1) (smoothedPerm (D₁.resolveLast true) u.1) :=
      (sameBaseCycles_subdivideDart D d₀ hd₀ u.1).ofEq (by rw [h1])
    have hA : D₁.dartA (Fin.last n) = d₀.castSucc := by
      dsimp only [D₁, CheckerboardLinkDiagram.r1RightCurl]; simp
    have hB : D₁.dartB (Fin.last n) = Fin.last m := by
      dsimp only [D₁, CheckerboardLinkDiagram.r1RightCurl]; simp
    have hne : D₁.dartA (Fin.last n) ≠ D₁.dartB (Fin.last n) := D₁.dart_ne (Fin.last n)
    have hinter := sameBasePlusBigon_intertwines_bigonMerge h t Hiso Hsub
      d₀ (D₁.dartA (Fin.last n)) (D₁.dartB (Fin.last n)) hne
      (smoothedPerm_resolveLast_true_eq D₁ u.1)
      (Or.inl ⟨(cycleRepOf_congr_arg _ hA).trans (Hiso.baseRep_cycleRepOf d₀).symm, by
        refine (cycleRepOf_congr_arg _ hB).trans (Subtype.ext ?_)
        change cycleMin (smoothedPerm (D₁.resolveLast false) u.1) (Fin.last m) = Fin.last m
        exact (cycleMin_congr_perm (by rw [h0, smoothedPerm_addIsolatedCircle]) _).trans
          (cycleMin_liftFinPerm_last _)⟩)
      ((cycleRepOf_congr_arg _ hA).trans (Hsub.baseRep_cycleRepOf d₀).symm)
      (fun idx => φ idx u)
    exact hinter.symm
  let E_cone := twoStateOuterCone_natChainIso E₀ E₁
    (outerCircleMergeNatMap αX) (D₁.lastCrossingChainMap R h t) hcomm
  exact (NatStrongDR.ofIso ((diagramSuccConeIso R h t D₁).symm.trans E_cone.symm)).trans
    (outerCircleMergeCone_sdr αX)

/-- **General `(n + 1)`-Crossing Reidemeister Move I (Right Curl) Chain-Homotopy Equivalence**:
for *every* `D : CheckerboardLinkDiagram n m` and crossing-free dart `d₀ : Fin m`,
`(D.r1RightCurl d₀ hd₀).toNatCochainComplex R h t` is chain-homotopy equivalent to
`D.toNatCochainComplex R h t` over *every* commutative ring `R` and arbitrary `h, t : R`. -/
def diagram_reidemeister1_right_natChainHomotopyEquiv
    {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    NatChainHomotopyEquiv ((D.r1RightCurl d₀ hd₀).toNatCochainComplex R h t)
                          (D.toNatCochainComplex R h t) :=
  (diagram_reidemeister1_right_sdr R h t D d₀ hd₀).toNatChainHomotopyEquiv

/-- Strong deformation retraction
`(D.r1LeftCurl d₀ hd₀).toNatCochainComplex R h t → shiftSuccNatComplex (D.toNatCochainComplex R h t)`. -/
def diagram_reidemeister1_left_shifted_sdr {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    NatStrongDR ((D.r1LeftCurl d₀ hd₀).toNatCochainComplex R h t)
                (shiftSuccNatComplex (D.toNatCochainComplex R h t)) := by
  let D₁ := D.r1LeftCurl d₀ hd₀
  have h0 : D₁.resolveLast false = D.subdivideDart d₀ := r1LeftCurl_resolveLast_false D d₀ hd₀
  have h1 : D₁.resolveLast true = D.addIsolatedCircle := r1LeftCurl_resolveLast_true D d₀ hd₀
  let E₀ := (subdivideDart_natChainIso_inv R h t D d₀ hd₀).trans (diagramCongrIso R h t h0.symm)
  let E₁ := (addIsolatedCircle_natChainIso_inv R h t D).trans (diagramCongrIso R h t h1.symm)
  let αXh := diagramDartMulEndo R h t D d₀ ⟨-h, 1⟩
  have hcomm : ∀ k : ℕ,
      (E₁.equiv k).toLinearMap.comp ((outerCircleSplitNatMap αXh).f k) =
        ((D₁.lastCrossingChainMap R h t).f k).comp (E₀.equiv k).toLinearMap := by
    intro k
    refine LinearMap.ext (fun g => funext (fun u => ?_))
    let Hsub : SameBaseCycles Fin.castSucc
        (smoothedPerm D u.1) (smoothedPerm (D₁.resolveLast false) u.1) :=
      (sameBaseCycles_subdivideDart D d₀ hd₀ u.1).ofEq (by rw [h0])
    let Hiso : SameBasePlusBigon Fin.castSucc (Fin.last m)
        (smoothedPerm D u.1) (smoothedPerm (D₁.resolveLast true) u.1) :=
      (sameBasePlusBigon_addIsolatedCircle D u.1).ofEq (by rw [h1])
    have hA : D₁.dartA (Fin.last n) = d₀.castSucc := by
      dsimp only [D₁, CheckerboardLinkDiagram.r1LeftCurl,
        CheckerboardLinkDiagram.r1RightCurl]; simp
    have hB : D₁.dartB (Fin.last n) = Fin.last m := by
      dsimp only [D₁, CheckerboardLinkDiagram.r1LeftCurl,
        CheckerboardLinkDiagram.r1RightCurl]; simp
    have hne : D₁.dartA (Fin.last n) ≠ D₁.dartB (Fin.last n) := D₁.dart_ne (Fin.last n)
    have hsubY : cycleRepOf (smoothedPerm (D₁.resolveLast false) u.1) (D₁.dartB (Fin.last n)) =
        Hsub.baseRep (cycleRepOf (smoothedPerm D u.1) d₀) := by
      refine (cycleRepOf_congr_arg _ hB).trans (Subtype.ext ?_)
      change cycleMin (smoothedPerm (D₁.resolveLast false) u.1) (Fin.last m) =
        (cycleMin (smoothedPerm D u.1) d₀).castSucc
      exact (cycleMin_congr_perm (by rw [h0, smoothedPerm_subdivideDart D d₀ hd₀ u.1]) _).trans
        (cycleMin_subdividePerm_last _ d₀)
    have hinter := sameBasePlusBigon_intertwines_bigonSplit h t Hsub Hiso
      d₀ (D₁.dartA (Fin.last n)) (D₁.dartB (Fin.last n)) hne
      (smoothedPerm_resolveLast_true_eq D₁ u.1)
      ((cycleRepOf_congr_arg _ hA).trans (Hsub.baseRep_cycleRepOf d₀).symm)
      hsubY
      (Or.inl ⟨(cycleRepOf_congr_arg _ hA).trans (Hiso.baseRep_cycleRepOf d₀).symm, by
        refine (cycleRepOf_congr_arg _ hB).trans (Subtype.ext ?_)
        change cycleMin (smoothedPerm (D₁.resolveLast true) u.1) (Fin.last m) = Fin.last m
        exact (cycleMin_congr_perm (by rw [h1, smoothedPerm_addIsolatedCircle]) _).trans
          (cycleMin_liftFinPerm_last _)⟩)
      (g u)
    have hite :
        Hiso.stateBackEquiv R (fun idx => ((outerCircleSplitNatMap αXh).f k g idx) u) =
          Hiso.stateBackEquiv R (fun idx =>
            if idx.down = 0 then
              circleFrobeniusMul h t (cycleRepOf (smoothedPerm D u.1) d₀) ⟨-h, 1⟩ (g u)
            else g u) := by
      congr 1; funext idx
      change (if idx.down = 0 then (αXh.f k) g else g) u =
        if idx.down = 0 then ((αXh.f k) g) u else g u
      by_cases h0' : idx.down = 0 <;> simp [h0']
    exact hite.trans hinter.symm
  let E_cone := twoStateOuterCone_natChainIso E₀ E₁
    (outerCircleSplitNatMap αXh) (D₁.lastCrossingChainMap R h t) hcomm
  exact (NatStrongDR.ofIso ((diagramSuccConeIso R h t D₁).symm.trans E_cone.symm)).trans
    (outerCircleSplitCone_sdr αXh)

/-- **General `(n + 1)`-Crossing Reidemeister Move I (Left Curl, Writhe-Shifted `[+1]`)
Chain-Homotopy Equivalence**:
for *every* `D : CheckerboardLinkDiagram n m` and crossing-free dart `d₀ : Fin m`,
`(D.r1LeftCurl d₀ hd₀).toNatCochainComplex R h t` is chain-homotopy equivalent to
`shiftSuccNatComplex (D.toNatCochainComplex R h t)` over *every* commutative ring `R` and arbitrary
`h, t : R`. -/
def diagram_reidemeister1_left_shifted_natChainHomotopyEquiv
    {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    NatChainHomotopyEquiv ((D.r1LeftCurl d₀ hd₀).toNatCochainComplex R h t)
                          (shiftSuccNatComplex (D.toNatCochainComplex R h t)) :=
  (diagram_reidemeister1_left_shifted_sdr R h t D d₀ hd₀).toNatChainHomotopyEquiv

/-- Explicit writhe-shift cohomology consequences for `D.r1LeftCurl d₀ hd₀`: unshifted `H⁰` vanishes
and `H¹(D.r1LeftCurl d₀ hd₀) ≃ₗ[R] H⁰(D)`. -/
def diagram_reidemeister1_left_HOneEquivHZero
    {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    ((D.r1LeftCurl d₀ hd₀).toNatCochainComplex R h t).HSucc 0 ≃ₗ[R]
      (D.toNatCochainComplex R h t).HZero :=
  ((diagram_reidemeister1_left_shifted_natChainHomotopyEquiv R h t D d₀ hd₀).HSuccLinearEquiv 0).trans
    (shiftSuccNatComplex_HOneEquivHZero (D.toNatCochainComplex R h t))

end ReidemeisterMoveOne

end

end TruthMines.SmoothPoincare4D
