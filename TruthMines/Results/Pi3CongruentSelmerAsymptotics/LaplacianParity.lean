module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# `𝔽₂`-Laplacian Characteristic-Vector Rank-Parity Theorem for `π/3`-Congruent `2`-Selmer Groups

For any symmetric Laplacian matrix `L : Matrix (Fin k) (Fin k) (ZMod 2)` (`Lᵀ = L`) satisfying
`L *ᵥ 1 = 0` and any diagonal vector `t : Fin k → ZMod 2`, the positive `2`-Selmer `𝔽₂`-subspace

  `selmerPlusSubmodule L t = { (x, y) ∈ 𝔽₂ᵏ × 𝔽₂ᵏ | L *ᵥ x + t ⊙ y = 0 ∧ L *ᵥ y = 0 }`

has cardinality `2 ^ finrank(selmerPlusSubmodule L t)` and satisfies:
- `1 ≤ finrank (selmerPlusSubmodule L t)` whenever `1 ≤ k` (via `(1, 0) ≠ (0, 0)`), and
- `Even (finrank (selmerPlusSubmodule L t)) ↔ (∑ i, t i) = 0`,

so the `2`-Selmer rank `s = finrank (selmerPlusSubmodule L t) - 1` is **even** when
`∑ i, t i = 1` (`(3 / n) = -1`, i.e. `n ≡ 5 (mod 24)`) and **odd** when
`∑ i, t i = 0` (`(3 / n) = +1`, i.e. `n ≡ 13 (mod 24)`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.Pi3CongruentSelmerAsymptotics

open Matrix
open scoped BigOperators

/-- In `ZMod 2`, every element equals its square `x * x = x`. -/
theorem zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

/-- In `ZMod 2`, every nonzero element is `1`. -/
theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

/-- In `ZMod 2`, `x + x = 0`. -/
theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

/-! ## Section 1: Characteristic-Vector Dimension-Parity Theorem Over `𝔽₂` -/

/-- **Characteristic-Vector Parity Theorem over `𝔽₂`**:
On any finite-dimensional `ZMod 2`-vector space `W`, if `β : W →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2)`
is symmetric (`∀ x y, β x y = β y x`), nondegenerate (`LinearMap.ker β = ⊥`), and has
characteristic vector `u : W` (`∀ w, β w w = β u w`), then
`Even (Module.finrank (ZMod 2) W) ↔ β u u = 0`. -/
theorem even_finrank_iff_charVec_zero :
    ∀ (n : ℕ) (W : Type*) [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) W],
      Module.finrank (ZMod 2) W = n →
      ∀ (β : W →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2)) (u : W),
        (∀ x y : W, β x y = β y x) →
        LinearMap.ker β = ⊥ →
        (∀ w : W, β w w = β u w) →
        (Even (Module.finrank (ZMod 2) W) ↔ β u u = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ hn β u hsymm hker hchar
    rw [hn]
    by_cases hu0 : u = 0
    · subst hu0
      have hkuu : (β 0) 0 = 0 := by simp
      rw [hkuu, eq_self, iff_true]
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · exact ⟨0, rfl⟩
      · have hnt : Nontrivial W := Module.nontrivial_of_finrank_pos (hn.symm ▸ hnpos)
        obtain ⟨e, he0⟩ := exists_ne (0 : W)
        have hβe : β e ≠ 0 := fun h ↦ he0 ((LinearMap.ker_eq_bot.mp hker) (by simpa using h))
        have hex_f : ∃ f : W, β e f ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hβe (LinearMap.ext hall)
        rcases hex_f with ⟨f, hef_ne⟩
        have hef : β e f = 1 := zmod2_eq_one_of_ne_zero hef_ne
        have hfe : β f e = 1 := (hsymm f e).trans hef
        have hee : β e e = 0 := by rw [hchar e, map_zero, LinearMap.zero_apply]
        have hff : β f f = 0 := by rw [hchar f, map_zero, LinearMap.zero_apply]
        let P : W →ₗ[ZMod 2] W :=
          (β.flip f).smulRight e + (β.flip e).smulRight f
        have hP_apply (w : W) : P w = (β w f) • e + (β w e) • f := rfl
        have hPe : P e = e := by simp [hP_apply, hee, hef]
        have hPf : P f = f := by simp [hP_apply, hfe, hff]
        let W' := LinearMap.ker P
        have hmem_W' (w : W) : w ∈ W' ↔ β e w = 0 ∧ β f w = 0 := by
          change P w = 0 ↔ _
          rw [hP_apply]
          constructor
          · intro h0
            have h1 : β e ((β w f) • e + (β w e) • f) = 0 := by rw [h0, map_zero]
            have h2 : β f ((β w f) • e + (β w e) • f) = 0 := by rw [h0, map_zero]
            simp only [map_add, map_smul, hee, hef, hfe, hff, smul_eq_mul, mul_zero, mul_one,
              zero_add, add_zero] at h1 h2
            exact ⟨(hsymm e w).trans h1, (hsymm f w).trans h2⟩
          · rintro ⟨hew, hfw⟩
            rw [hsymm w f, hfw, hsymm w e, hew, zero_smul, zero_smul, add_zero]
        let φ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] LinearMap.range P :=
          { toFun := fun c ↦ ⟨c 0 • e + c 1 • f,
              ⟨c 0 • e + c 1 • f, by simp [map_add, map_smul, hPe, hPf]⟩⟩
            map_add' := fun a b ↦ by ext; simp [add_smul]; abel
            map_smul' := fun r a ↦ by ext; simp [mul_smul, smul_add] }
        have hφ_bij : Function.Bijective φ := by
          refine ⟨?_, ?_⟩
          · intro a b hab
            have hval : a 0 • e + a 1 • f = b 0 • e + b 1 • f := congrArg Subtype.val hab
            ext i
            fin_cases i
            · have := congrArg (fun x ↦ β f x) hval
              simpa [map_add, map_smul, hfe, hff] using this
            · have := congrArg (fun x ↦ β e x) hval
              simpa [map_add, map_smul, hee, hef] using this
          · rintro ⟨_, ⟨w, rfl⟩⟩
            refine ⟨![β w f, β w e], ?_⟩
            ext
            simp [φ, hP_apply]
        have hrP : Module.finrank (ZMod 2) (LinearMap.range P) = 2 := by
          rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hφ_bij),
            Module.finrank_fin_fun]
        have hrnk := LinearMap.finrank_range_add_finrank_ker P
        rw [hrP, hn] at hrnk
        change 2 + Module.finrank (ZMod 2) W' = n at hrnk
        have hn' : Module.finrank (ZMod 2) W' = n - 2 := by omega
        have hlt : n - 2 < n := by omega
        let β' : W' →ₗ[ZMod 2] (W' →ₗ[ZMod 2] ZMod 2) :=
          { toFun := fun x ↦ (β x.1).comp W'.subtype
            map_add' := fun x₁ x₂ ↦ by ext y; simp
            map_smul' := fun r x ↦ by ext y; simp }
        have hβ'_apply (x y : W') : β' x y = β x.1 y.1 := rfl
        have hker' : LinearMap.ker β' = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro x hx
          have hxW' := (hmem_W' x.1).mp x.2
          have hβx : β x.1 = 0 := by
            ext w
            have hw' : w - P w ∈ W' := by
              rw [hmem_W']
              simp [hP_apply, map_sub, map_add, map_smul, hee, hef, hfe, hff,
                hsymm e w, hsymm f w]
            have h0 : β' x ⟨w - P w, hw'⟩ = 0 := by
              rw [LinearMap.mem_ker.mp hx]; rfl
            rw [hβ'_apply, map_sub, hP_apply, map_add, map_smul, map_smul,
              hsymm x.1 e, hxW'.1, hsymm x.1 f, hxW'.2] at h0
            simpa using h0
          exact Subtype.ext ((LinearMap.ker_eq_bot.mp hker) (by simpa using hβx))
        have hih := ih (n - 2) hlt W' hn' β' 0
          (fun x y ↦ hsymm x.1 y.1) hker'
          (fun w ↦ by rw [hβ'_apply, hchar w.1]; simp)
        have hβ'00 : (β' 0) 0 = 0 := by simp
        rw [hn', hβ'00, eq_self, iff_true] at hih
        have hne2 : n = (n - 2) + 2 := by omega
        rw [hne2]
        exact hih.add ⟨1, rfl⟩
    · by_cases huu : β u u = 0
      · rw [huu, eq_self, iff_true]
        have hβu : β u ≠ 0 := fun h ↦ hu0 ((LinearMap.ker_eq_bot.mp hker) (by simpa using h))
        have hex_v : ∃ v : W, β u v ≠ 0 := by
          by_contra hall; push Not at hall; exact hβu (LinearMap.ext hall)
        rcases hex_v with ⟨v, huv_ne⟩
        have huv : β u v = 1 := zmod2_eq_one_of_ne_zero huv_ne
        have hvu : β v u = 1 := (hsymm v u).trans huv
        have hvv : β v v = 1 := (hchar v).trans huv
        let P : W →ₗ[ZMod 2] W :=
          (β.flip u + β.flip v).smulRight u + (β.flip u).smulRight v
        have hP_apply (w : W) : P w = (β w u + β w v) • u + (β w u) • v := rfl
        have hPu : P u = u := by simp [hP_apply, huu, huv]
        have hPv : P v = v := by simp [hP_apply, hvu, hvv, zmod2_add_self]
        let W' := LinearMap.ker P
        have hmem_W' (w : W) : w ∈ W' ↔ β u w = 0 ∧ β v w = 0 := by
          change P w = 0 ↔ _
          rw [hP_apply]
          constructor
          · intro h0
            have h1 : β u (((β w u + β w v) • u) + (β w u) • v) = 0 := by rw [h0, map_zero]
            have h2 : β v (((β w u + β w v) • u) + (β w u) • v) = 0 := by rw [h0, map_zero]
            simp only [map_add, map_smul, huu, huv, hvu, hvv, smul_eq_mul, mul_zero, mul_one,
              zero_add] at h1 h2
            have hwu : β w u = 0 := h1
            rw [hwu, zero_add, add_zero] at h2
            exact ⟨(hsymm u w).trans hwu, (hsymm v w).trans h2⟩
          · rintro ⟨huw, hvw⟩
            rw [hsymm w u, huw, hsymm w v, hvw, add_zero, zero_smul, zero_smul, add_zero]
        let φ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] LinearMap.range P :=
          { toFun := fun c ↦ ⟨c 0 • u + c 1 • v,
              ⟨c 0 • u + c 1 • v, by simp [map_add, map_smul, hPu, hPv]⟩⟩
            map_add' := fun a b ↦ by ext; simp [add_smul]; abel
            map_smul' := fun r a ↦ by ext; simp [mul_smul, smul_add] }
        have hφ_bij : Function.Bijective φ := by
          refine ⟨?_, ?_⟩
          · intro a b hab
            have hval : a 0 • u + a 1 • v = b 0 • u + b 1 • v := congrArg Subtype.val hab
            have h1 := congrArg (fun x ↦ β u x) hval
            simp only [map_add, map_smul, huu, huv, smul_eq_mul, mul_zero, mul_one,
              zero_add] at h1
            have h2 := congrArg (fun x ↦ β v x) hval
            simp only [map_add, map_smul, hvu, hvv, smul_eq_mul, mul_one, h1] at h2
            have ha0 : a 0 = b 0 := add_right_cancel h2
            ext i
            fin_cases i
            · exact ha0
            · exact h1
          · rintro ⟨_, ⟨w, rfl⟩⟩
            refine ⟨![β w u + β w v, β w u], ?_⟩
            ext
            simp [φ, hP_apply]
        have hrP : Module.finrank (ZMod 2) (LinearMap.range P) = 2 := by
          rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hφ_bij),
            Module.finrank_fin_fun]
        have hrnk := LinearMap.finrank_range_add_finrank_ker P
        rw [hrP, hn] at hrnk
        change 2 + Module.finrank (ZMod 2) W' = n at hrnk
        have hn' : Module.finrank (ZMod 2) W' = n - 2 := by omega
        have hlt : n - 2 < n := by omega
        let β' : W' →ₗ[ZMod 2] (W' →ₗ[ZMod 2] ZMod 2) :=
          { toFun := fun x ↦ (β x.1).comp W'.subtype
            map_add' := fun x₁ x₂ ↦ by ext y; simp
            map_smul' := fun r x ↦ by ext y; simp }
        have hβ'_apply (x y : W') : β' x y = β x.1 y.1 := rfl
        have hker' : LinearMap.ker β' = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro x hx
          have hxW' := (hmem_W' x.1).mp x.2
          have hβx : β x.1 = 0 := by
            ext w
            have hw' : w - P w ∈ W' := by
              rw [hmem_W']
              simp only [hP_apply, map_sub, map_add, map_smul, huu, huv, hvu, hvv,
                smul_eq_mul, mul_zero, mul_one, zero_add, hsymm u w, hsymm v w]
              refine ⟨sub_self _, ?_⟩
              have : β w u + β w v + β w u = β w v := by
                rw [add_right_comm, zmod2_add_self, zero_add]
              rw [this, sub_self]
            have h0 : β' x ⟨w - P w, hw'⟩ = 0 := by
              rw [LinearMap.mem_ker.mp hx]; rfl
            rw [hβ'_apply, map_sub, hP_apply, map_add, map_smul, map_smul,
              hsymm x.1 u, hxW'.1, hsymm x.1 v, hxW'.2] at h0
            simpa using h0
          exact Subtype.ext ((LinearMap.ker_eq_bot.mp hker) (by simpa using hβx))
        have hih := ih (n - 2) hlt W' hn' β' 0
          (fun x y ↦ hsymm x.1 y.1) hker'
          (fun w ↦ by
            have hw := (hmem_W' w.1).mp w.2
            rw [hβ'_apply, hchar w.1, hw.1]
            simp)
        have hβ'00 : (β' 0) 0 = 0 := by simp
        rw [hn', hβ'00, eq_self, iff_true] at hih
        have hne2 : n = (n - 2) + 2 := by omega
        rw [hne2]
        exact hih.add ⟨1, rfl⟩
      · have huu1 : β u u = 1 := zmod2_eq_one_of_ne_zero huu
        rw [iff_false_right huu]
        let P : W →ₗ[ZMod 2] W := (β.flip u).smulRight u
        have hP_apply (w : W) : P w = (β w u) • u := rfl
        have hPu : P u = u := by simp [hP_apply, huu1]
        let W' := LinearMap.ker P
        have hmem_W' (w : W) : w ∈ W' ↔ β u w = 0 := by
          change P w = 0 ↔ _
          rw [hP_apply]
          constructor
          · intro h0
            have h1 : β u ((β w u) • u) = 0 := by rw [h0, map_zero]
            simp only [map_smul, huu1, smul_eq_mul, mul_one] at h1
            exact (hsymm u w).trans h1
          · intro huw
            rw [hsymm w u, huw, zero_smul]
        let φ : ZMod 2 →ₗ[ZMod 2] LinearMap.range P :=
          { toFun := fun c ↦ ⟨c • u, ⟨c • u, by simp [map_smul, hPu]⟩⟩
            map_add' := fun a b ↦ by ext; simp [add_smul]
            map_smul' := fun r a ↦ by ext; simp [mul_smul] }
        have hφ_bij : Function.Bijective φ := by
          refine ⟨?_, ?_⟩
          · intro a b hab
            have hval : a • u = b • u := congrArg Subtype.val hab
            have h1 := congrArg (fun x ↦ β u x) hval
            simpa [map_smul, huu1] using h1
          · rintro ⟨_, ⟨w, rfl⟩⟩
            exact ⟨β w u, by ext; simp [φ, hP_apply]⟩
        have hrP : Module.finrank (ZMod 2) (LinearMap.range P) = 1 := by
          rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hφ_bij),
            Module.finrank_self]
        have hrnk := LinearMap.finrank_range_add_finrank_ker P
        rw [hrP, hn] at hrnk
        change 1 + Module.finrank (ZMod 2) W' = n at hrnk
        have hn' : Module.finrank (ZMod 2) W' = n - 1 := by omega
        have hlt : n - 1 < n := by omega
        let β' : W' →ₗ[ZMod 2] (W' →ₗ[ZMod 2] ZMod 2) :=
          { toFun := fun x ↦ (β x.1).comp W'.subtype
            map_add' := fun x₁ x₂ ↦ by ext y; simp
            map_smul' := fun r x ↦ by ext y; simp }
        have hβ'_apply (x y : W') : β' x y = β x.1 y.1 := rfl
        have hker' : LinearMap.ker β' = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro x hx
          have hxW' := (hmem_W' x.1).mp x.2
          have hβx : β x.1 = 0 := by
            ext w
            have hw' : w - P w ∈ W' := by
              rw [hmem_W']
              simp [hP_apply, map_sub, map_smul, huu1, hsymm u w]
            have h0 : β' x ⟨w - P w, hw'⟩ = 0 := by
              rw [LinearMap.mem_ker.mp hx]; rfl
            rw [hβ'_apply, map_sub, hP_apply, map_smul, hsymm x.1 u, hxW'] at h0
            simpa using h0
          exact Subtype.ext ((LinearMap.ker_eq_bot.mp hker) (by simpa using hβx))
        have hih := ih (n - 1) hlt W' hn' β' 0
          (fun x y ↦ hsymm x.1 y.1) hker'
          (fun w ↦ by
            have hw := (hmem_W' w.1).mp w.2
            rw [hβ'_apply, hchar w.1, hw]
            simp)
        have hβ'00 : (β' 0) 0 = 0 := by simp
        rw [hn', hβ'00, eq_self, iff_true] at hih
        have hne1 : n = (n - 1) + 1 := by omega
        rw [hne1, Nat.even_add_one, not_not]
        exact hih

/-! ## Section 2: `𝔽₂`-Laplacian Block System `L x + t ⊙ y = 0, L y = 0` -/

/-- The `𝔽₂`-subspace `{ (x, y) ∈ 𝔽₂ᵏ × 𝔽₂ᵏ | L *ᵥ x + t ⊙ y = 0 ∧ L *ᵥ y = 0 }`. -/
def selmerPlusSubmodule {k : ℕ} (L : Matrix (Fin k) (Fin k) (ZMod 2)) (t : Fin k → ZMod 2) :
    Submodule (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2)) where
  carrier := {p | L.mulVec p.1 + (fun i ↦ t i * p.2 i) = 0 ∧ L.mulVec p.2 = 0}
  zero_mem' := ⟨by ext i; simp, by simp⟩
  add_mem' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
    refine ⟨?_, ?_⟩
    · have hmul : (fun i ↦ t i * (y₁ i + y₂ i)) =
          (fun i ↦ t i * y₁ i) + (fun i ↦ t i * y₂ i) := by
        ext i; simp [mul_add]
      change L.mulVec (x₁ + x₂) + (fun i ↦ t i * (y₁ i + y₂ i)) = 0
      rw [Matrix.mulVec_add, hmul, add_add_add_comm, h1a, h2a, add_zero]
    · change L.mulVec (y₁ + y₂) = 0
      rw [Matrix.mulVec_add, h1b, h2b, add_zero]
  smul_mem' := by
    rintro c ⟨x, y⟩ ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · change L.mulVec (c • x) + (fun i ↦ t i * (c • y) i) = 0
      have hmul : (fun i ↦ t i * (c • y) i) = c • (fun i ↦ t i * y i) := by
        ext i; simp [mul_left_comm]
      rw [Matrix.mulVec_smul, hmul, ← smul_add, ha, smul_zero]
    · change L.mulVec (c • y) = 0
      rw [Matrix.mulVec_smul, hb, smul_zero]

/-- Orthogonal complement characterization of `range (L.mulVecLin)` for symmetric `L` over `𝔽₂`. -/
theorem mem_range_mulVecLin_iff_dotProduct_ker {k : ℕ}
    {L : Matrix (Fin k) (Fin k) (ZMod 2)} (hL_symm : L.IsSymm) (w : Fin k → ZMod 2) :
    w ∈ LinearMap.range L.mulVecLin ↔
      ∀ z : Fin k → ZMod 2, L.mulVec z = 0 → dotProduct z w = 0 := by
  let K := LinearMap.ker L.mulVecLin
  let toDual : (Fin k → ZMod 2) →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun v ↦
        { toFun := fun z ↦ dotProduct z.1 v
          map_add' := fun z₁ z₂ ↦ add_dotProduct z₁.1 z₂.1 v
          map_smul' := fun r z ↦ by simp [smul_dotProduct] }
      map_add' := fun v₁ v₂ ↦ by ext z; exact dotProduct_add z.1 v₁ v₂
      map_smul' := fun r v ↦ by ext z; simp [dotProduct_smul] }
  have hle : LinearMap.range L.mulVecLin ≤ LinearMap.ker toDual := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    ext ⟨z, hz⟩
    change dotProduct z (L.mulVec x) = 0
    have hz0 : L.mulVec z = 0 := hz
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hL_symm.eq, hz0, zero_dotProduct]
  have hsurj : Function.Surjective toDual := by
    intro ψ
    obtain ⟨proj, hproj⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
    let ψ' : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ψ.comp proj
    refine ⟨fun i ↦ ψ' (Pi.single i 1), ?_⟩
    ext ⟨z, hz⟩
    change ∑ i : Fin k, z i * ψ' (Pi.single i 1) = ψ ⟨z, hz⟩
    have hsum : z = ∑ i : Fin k, z i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hmap : ψ' z = ∑ i : Fin k, z i * ψ' (Pi.single i 1) := by
      conv_lhs => rw [hsum]
      simp [map_sum, map_smul]
    rw [← hmap]
    have h1 := LinearMap.congr_fun hproj ⟨z, hz⟩
    change proj z = ⟨z, hz⟩ at h1
    change ψ (proj z) = ψ ⟨z, hz⟩
    rw [h1]
  have hrnk_L := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
  have hrnk_D := LinearMap.finrank_range_add_finrank_ker toDual
  have hrange_D : Module.finrank (ZMod 2) (LinearMap.range toDual) =
      Module.finrank (ZMod 2) (K →ₗ[ZMod 2] ZMod 2) := by
    rw [LinearMap.range_eq_top.mpr hsurj]
    exact finrank_top _ _
  have hdual_K : Module.finrank (ZMod 2) (K →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) K := by
    let b := Module.finBasis (ZMod 2) K
    have heq := LinearEquiv.finrank_eq (b.constr (ZMod 2) (M' := ZMod 2))
    rw [← heq, Module.finrank_pi, Fintype.card_fin]
  rw [hrange_D, hdual_K] at hrnk_D
  have hfin_eq : Module.finrank (ZMod 2) (LinearMap.range L.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.ker toDual) := by
    change _ + Module.finrank (ZMod 2) K = _ at hrnk_L
    omega
  have hsub_eq : LinearMap.range L.mulVecLin = LinearMap.ker toDual :=
    Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  rw [hsub_eq, LinearMap.mem_ker]
  constructor
  · intro h z hz
    have := LinearMap.congr_fun h ⟨z, hz⟩
    exact this
  · intro h
    ext ⟨z, hz⟩
    exact h z hz

/-- **Main `𝔽₂`-Laplacian Rank-Parity Theorem**:
For any symmetric `L : Matrix (Fin k) (Fin k) (ZMod 2)` with `L *ᵥ (fun _ ↦ 1) = 0` and any
`t : Fin k → ZMod 2`:
1. `Even (Module.finrank (ZMod 2) (selmerPlusSubmodule L t)) ↔ (∑ i : Fin k, t i) = 0`;
2. If `1 ≤ k`, then `1 ≤ Module.finrank (ZMod 2) (selmerPlusSubmodule L t)`;
3. `Nat.card (selmerPlusSubmodule L t) = 2 ^ Module.finrank (ZMod 2) (selmerPlusSubmodule L t)`. -/
theorem selmerPlusSubmodule_finrank_parity_and_card {k : ℕ}
    {L : Matrix (Fin k) (Fin k) (ZMod 2)} {t : Fin k → ZMod 2}
    (hL_symm : L.IsSymm) (hL_one : L.mulVec (fun _ ↦ 1) = 0) :
    (Even (Module.finrank (ZMod 2) (selmerPlusSubmodule L t)) ↔ (∑ i : Fin k, t i) = 0) ∧
    (1 ≤ k → 1 ≤ Module.finrank (ZMod 2) (selmerPlusSubmodule L t)) ∧
    Nat.card (selmerPlusSubmodule L t) =
      2 ^ Module.finrank (ZMod 2) (selmerPlusSubmodule L t) := by
  let S := selmerPlusSubmodule L t
  let K := LinearMap.ker L.mulVecLin
  let B : K →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun z ↦
        { toFun := fun y ↦ ∑ i : Fin k, t i * z.1 i * y.1 i
          map_add' := fun y₁ y₂ ↦ by
            simp only [Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          map_smul' := fun r y ↦ by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring }
      map_add' := fun z₁ z₂ ↦ by
        ext y
        simp only [Submodule.coe_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      map_smul' := fun r z ↦ by
        ext y
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, LinearMap.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  have hB_symm (z y : K) : B z y = B y z := by
    change ∑ i : Fin k, t i * z.1 i * y.1 i = ∑ i : Fin k, t i * y.1 i * z.1 i
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  let π₂ : S →ₗ[ZMod 2] K :=
    { toFun := fun p ↦ ⟨p.1.2, p.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_π₂ : Module.finrank (ZMod 2) (LinearMap.ker π₂) = Module.finrank (ZMod 2) K := by
    let eLin : K →ₗ[ZMod 2] LinearMap.ker π₂ :=
      { toFun := fun x ↦ ⟨⟨(x.1, 0), ⟨by
            have hx0 : L.mulVec x.1 = 0 := x.2
            ext i; simp [hx0], by simp⟩⟩, by ext; rfl⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let e : K ≃ₗ[ZMod 2] LinearMap.ker π₂ :=
      LinearEquiv.ofBijective eLin
        ⟨fun a b h ↦ Subtype.ext (congrArg (fun q ↦ q.1.1.1) h),
         fun ⟨⟨⟨x, y⟩, hx, _⟩, hy0⟩ ↦ by
          have hy : y = 0 := congrArg Subtype.val hy0
          subst hy
          have hx' : L.mulVec x = 0 := by
            ext i
            have := congrFun hx i
            simpa using this
          exact ⟨⟨x, hx'⟩, rfl⟩⟩
    exact (LinearEquiv.finrank_eq e).symm
  have hrange_π₂ : LinearMap.range π₂ = LinearMap.ker B := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨⟨x, y'⟩, hxy, _⟩, hy_eq⟩
      have hy' : y' = y.1 := congrArg Subtype.val hy_eq
      subst hy'
      have hmem : (fun i ↦ t i * y.1 i) ∈ LinearMap.range L.mulVecLin := by
        refine ⟨-x, ?_⟩
        change L.mulVec (-x) = _
        rw [Matrix.mulVec_neg]
        have : L.mulVec x = -(fun i ↦ t i * y.1 i) := eq_neg_of_add_eq_zero_left hxy
        rw [this, neg_neg]
      have horth := (mem_range_mulVecLin_iff_dotProduct_ker hL_symm _).mp hmem
      ext z
      rw [hB_symm]
      change ∑ i : Fin k, t i * z.1 i * y.1 i = 0
      have h0 := horth z.1 z.2
      unfold dotProduct at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · intro hyB
      have horth : ∀ z : Fin k → ZMod 2, L.mulVec z = 0 →
          dotProduct z (fun i ↦ t i * y.1 i) = 0 := by
        intro z hz
        have h0 : B y ⟨z, hz⟩ = 0 := by rw [hyB]; rfl
        unfold dotProduct
        rw [← h0]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rcases (mem_range_mulVecLin_iff_dotProduct_ker hL_symm _).mpr horth with ⟨x, hx⟩
      refine ⟨⟨(-x, y.1), ⟨?_, y.2⟩⟩, Subtype.ext rfl⟩
      change L.mulVec (-x) + (fun i ↦ t i * y.1 i) = 0
      rw [Matrix.mulVec_neg, show L.mulVec x = (fun i ↦ t i * y.1 i) from hx, neg_add_cancel]
  have hrnk_π₂ := LinearMap.finrank_range_add_finrank_ker π₂
  rw [hrange_π₂, hker_π₂] at hrnk_π₂
  -- Pass to the nondegenerate quotient Q = K ⧸ ker B
  let N := LinearMap.ker B
  let Q := K ⧸ N
  have hQ_rnk : Module.finrank (ZMod 2) Q + Module.finrank (ZMod 2) N =
      Module.finrank (ZMod 2) K := by
    have := Submodule.finrank_quotient_add_finrank N
    exact this
  let Bbar_aux : K →ₗ[ZMod 2] (Q →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun z ↦ N.liftQ (B z) (by
        intro w hw
        rw [LinearMap.mem_ker, hB_symm]
        exact LinearMap.congr_fun hw z)
      map_add' := fun z₁ z₂ ↦ by ext q; simp
      map_smul' := fun r z ↦ by ext q; simp }
  let Bbar : Q →ₗ[ZMod 2] (Q →ₗ[ZMod 2] ZMod 2) :=
    N.liftQ Bbar_aux (by
      intro z hz
      rw [LinearMap.mem_ker]
      ext q
      change B z q = 0
      exact LinearMap.congr_fun hz q)
  have hBbar_mk (z w : K) : Bbar (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) = B z w := rfl
  have hBbar_symm (q₁ q₂ : Q) : Bbar q₁ q₂ = Bbar q₂ q₁ :=
    Quotient.inductionOn₂ q₁ q₂ fun z w ↦ hB_symm z w
  have hBbar_ker : LinearMap.ker Bbar = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    refine Quotient.inductionOn q (fun z hz ↦ ?_) hq
    change Submodule.Quotient.mk z = 0
    rw [Submodule.Quotient.mk_eq_zero]
    rw [LinearMap.mem_ker] at hz ⊢
    ext w
    exact LinearMap.congr_fun hz (Submodule.Quotient.mk w)
  let oneK : K := ⟨fun _ ↦ 1, hL_one⟩
  let u₀ : Q := Submodule.Quotient.mk oneK
  have hBbar_char (q : Q) : Bbar q q = Bbar u₀ q := by
    refine Quotient.inductionOn q fun z ↦ ?_
    change ∑ i : Fin k, t i * z.1 i * z.1 i = ∑ i : Fin k, t i * 1 * z.1 i
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, zmod2_mul_self, mul_one]
  have hBbar_u₀ : Bbar u₀ u₀ = ∑ i : Fin k, t i := by
    change ∑ i : Fin k, t i * 1 * 1 = ∑ i : Fin k, t i
    simp
  have hQ_even := even_finrank_iff_charVec_zero (Module.finrank (ZMod 2) Q) Q rfl
    Bbar u₀ hBbar_symm hBbar_ker hBbar_char
  rw [hBbar_u₀] at hQ_even
  have hparity_eq : Even (Module.finrank (ZMod 2) S) ↔ Even (Module.finrank (ZMod 2) Q) := by
    have hsum : Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) Q =
        2 * Module.finrank (ZMod 2) K := by
      change Module.finrank (ZMod 2) N + Module.finrank (ZMod 2) K =
        Module.finrank (ZMod 2) S at hrnk_π₂
      omega
    constructor <;> intro hev
    · obtain ⟨m, hm⟩ := hev
      refine ⟨Module.finrank (ZMod 2) K - m, ?_⟩
      omega
    · obtain ⟨m, hm⟩ := hev
      refine ⟨Module.finrank (ZMod 2) K - m, ?_⟩
      omega
  refine ⟨hparity_eq.trans hQ_even, ?_, ?_⟩
  · intro hk1
    let i₀ : Fin k := ⟨0, hk1⟩
    let v₁ : S := ⟨(fun _ ↦ 1, 0), ⟨by ext i; simp [hL_one], by simp⟩⟩
    have hv₁_ne : v₁ ≠ 0 := by
      intro h0
      have : (1 : ZMod 2) = 0 := congrFun (congrArg Prod.fst (congrArg Subtype.val h0)) i₀
      exact one_ne_zero this
    have : Nontrivial S := ⟨⟨v₁, 0, hv₁_ne⟩⟩
    exact Module.finrank_pos
  · have hbasis := Module.finBasis (ZMod 2) S
    have hcard := Nat.card_congr hbasis.equivFun.toEquiv
    rw [hcard, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

end TruthMines.Results.Pi3CongruentSelmerAsymptotics
