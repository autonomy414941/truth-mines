import Mathlib.LinearAlgebra.Basis.VectorSpace
import TruthMines.BinaryQFanoAlphaBounds.HyperplaneSectionDefs

/-!
# Symplectic Polarity on Spanning Hyperplane Sections (`|𝒳_H| ≥ 44`)

This module formalizes:

1. **Alternating Bilinear Forms and Symplectic Bases over `ZMod 2`** (`AltForm`,
   `exists_altForm_of_spanning_symmetric_forms`, `even_finrank_sub_radical`,
   `equiv_fin4_sympBit4`, `equiv_fin5_sympBit5`):
   self-contained pure-kernel proofs of the hyperbolic-pair orthogonal splitting, even rank of
   every alternating form over `𝔽_2`, and coordinate isomorphisms with `(Fin 4 → ZMod 2, sympBit4)`
   (nondegenerate `4`-spaces) and `(Fin 5 → ZMod 2, sympBit5)` (rank-`4` alternating `5`-spaces).
2. **Kurz Section 5 (`arXiv:2611.30333v1`, Lemmas 5.1–5.6 and Theorem 5.7)**:
   whenever the focal points `𝒜'_H` of a `HyperplaneSection H` span `H`, `𝒦` satisfies
   `44 ≤ (nonFocalPoints 𝒦).card` (and `(betaFlats 𝒦).card ≤ 19`).
-/

set_option autoImplicit false

namespace TruthMines.BinaryQFanoAlphaBounds

open scoped BigOperators
open Classical

/-! ## Section 1: Alternating Bilinear Forms and Symplectic Bases over `ZMod 2` -/

/-- An alternating `(ZMod 2)`-bilinear form `ω : W →ₗ (W →ₗ ZMod 2)` (`ω u u = 0`). -/
structure AltForm (W : Type*) [AddCommGroup W] [Module (ZMod 2) W] where
  toFun : W →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2)
  alt : ∀ w : W, toFun w w = 0

namespace AltForm

lemma symm {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ω : AltForm W) (u v : W) : ω.toFun u v = ω.toFun v u := by
  have h := ω.alt (u + v)
  simp only [map_add, LinearMap.add_apply, ω.alt, zero_add, add_zero] at h
  have h2 := congrArg (ω.toFun v u + ·) h
  rw [← add_assoc, zmod2_add_self, zero_add, add_zero] at h2
  exact h2

/-- Point orthogonal complement `u^⊥ = ker (ω u)`. -/
def orth {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ω : AltForm W) (u : W) : Submodule (ZMod 2) W :=
  LinearMap.ker (ω.toFun u)

/-- Subspace orthogonal complement `U^⊥ = {w ∈ W | ∀ u ∈ U, ω u w = 0}`. -/
def subspaceOrth {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ω : AltForm W) (U : Submodule (ZMod 2) W) : Submodule (ZMod 2) W where
  carrier := {w : W | ∀ u ∈ U, ω.toFun u w = 0}
  add_mem' ha hb u hu := by rw [map_add, ha u hu, hb u hu, add_zero]
  zero_mem' u _ := map_zero (ω.toFun u)
  smul_mem' c _ hw u hu := by rw [map_smul, hw u hu, smul_zero]

lemma mem_subspaceOrth {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ω : AltForm W) {U : Submodule (ZMod 2) W} {w : W} :
    w ∈ ω.subspaceOrth U ↔ ∀ u ∈ U, ω.toFun u w = 0 := Iff.rfl

/-- Radical `W^⊥ = ker ω.toFun`. -/
def radical {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ω : AltForm W) : Submodule (ZMod 2) W :=
  LinearMap.ker ω.toFun

lemma mem_radical_iff {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ω : AltForm W) {r : W} :
    r ∈ ω.radical ↔ ∀ w : W, ω.toFun r w = 0 := by
  simp [radical, LinearMap.ext_iff]

/-- Restriction of `ω` to a submodule `U ≤ W`. -/
def restrict {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ω : AltForm W) (U : Submodule (ZMod 2) W) : AltForm U where
  toFun :=
    { toFun := fun u => (ω.toFun u.1).comp U.subtype
      map_add' := fun u v => by ext x; simp
      map_smul' := fun c u => by ext x; simp }
  alt := fun u => ω.alt u.1

lemma mem_restrict_radical_iff {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ω : AltForm W) (U : Submodule (ZMod 2) W) (u : U) :
    u ∈ (ω.restrict U).radical ↔ (u : W) ∈ ω.subspaceOrth U := by
  rw [mem_radical_iff, mem_subspaceOrth]
  constructor
  · intro h x hx
    rw [ω.symm]
    exact h ⟨x, hx⟩
  · intro h ⟨x, hx⟩
    change ω.toFun u.1 x = 0
    rw [ω.symm]
    exact h x hx

/-- Descent of `ω` to a nondegenerate alternating form on `W ⧸ N` for any `N ≤ ω.radical`. -/
def descend {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ω : AltForm W) (N : Submodule (ZMod 2) W) (hN : N ≤ ω.radical) :
    AltForm (W ⧸ N) where
  toFun :=
    Submodule.liftQ N
      { toFun := fun u =>
          Submodule.liftQ N (ω.toFun u) (by
            intro r hr
            rw [LinearMap.mem_ker, ω.symm]
            exact (ω.mem_radical_iff.mp (hN hr)) u)
        map_add' := fun u v => by
          ext y
          simp
        map_smul' := fun c u => by
          ext y
          simp }
      (by
        intro r hr
        rw [LinearMap.mem_ker]
        ext y
        exact (ω.mem_radical_iff.mp (hN hr)) y)
  alt := by
    intro q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective N q
    exact ω.alt w

@[simp]
lemma descend_mk {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ω : AltForm W) (N : Submodule (ZMod 2) W) (hN : N ≤ ω.radical) (u v : W) :
    (ω.descend N hN).toFun (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      ω.toFun u v := rfl

lemma descend_radical_eq_bot {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ω : AltForm W) :
    (ω.descend ω.radical le_rfl).radical = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective ω.radical q
  rw [Submodule.Quotient.mk_eq_zero, mem_radical_iff]
  intro v
  exact (mem_radical_iff _).mp hq (Submodule.Quotient.mk v)

end AltForm

/-- Construction of an alternating `(ZMod 2)`-bilinear form from symmetric linear forms attached to
a spanning set `S ⊆ W` (simultaneously covering Kurz Lemma 5.3 and Lemma 6.1). -/
theorem exists_altForm_of_spanning_symmetric_forms {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] (S : Set W) (hspan : Submodule.span (ZMod 2) S = ⊤)
    (a : ∀ q ∈ S, (W →ₗ[ZMod 2] ZMod 2))
    (hdiag : ∀ q (hq : q ∈ S), a q hq q = 0)
    (hsym : ∀ q (hq : q ∈ S) r (hr : r ∈ S), a q hq r = a r hr q) :
    ∃ ω : AltForm W, ∀ q (hq : q ∈ S), ω.toFun q = a q hq := by
  obtain ⟨B, hBS, hspanB, hli⟩ := exists_linearIndependent (ZMod 2) S
  have htopB : Submodule.span (ZMod 2) B = ⊤ := hspanB.trans hspan
  let b : Module.Basis B (ZMod 2) W := Module.Basis.mk hli (by rw [Subtype.range_val, htopB])
  have hb_val : ∀ i : B, b i = i.1 := Module.Basis.mk_apply hli (by rw [Subtype.range_val, htopB])
  let M : W →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) :=
    b.constr (ZMod 2) (fun i : B => a i.1 (hBS i.2))
  have hM_basis : ∀ i : B, M i.1 = a i.1 (hBS i.2) := by
    intro i
    have h1 : M (b i) = a i.1 (hBS i.2) := b.constr_basis (ZMod 2) _ i
    rwa [hb_val i] at h1
  -- For every `r ∈ S`, `u ↦ M u r` agrees with `a r hr` on the basis `b`, hence everywhere!
  have hM_right_S : ∀ r (hr : r ∈ S) (u : W), M u r = a r hr u := by
    intro r hr
    let Lr : W →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u => M u r
        map_add' := fun u v => by simp
        map_smul' := fun c u => by simp }
    have heq : Lr = a r hr := by
      apply b.ext
      intro i
      dsimp [Lr]
      rw [hb_val i, hM_basis i, hsym i.1 (hBS i.2) r hr]
    intro u
    exact LinearMap.congr_fun heq u
  -- Therefore, for every `q ∈ S`, `M q` agrees with `a q hq` on the basis `b`, hence `M q = a q hq`!
  have hM_S : ∀ q (hq : q ∈ S), M q = a q hq := by
    intro q hq
    apply b.ext
    intro i
    rw [hb_val i, hM_right_S i.1 (hBS i.2) q, hsym i.1 (hBS i.2) q hq]
  -- Also `M` is symmetric everywhere since `M u` and `v ↦ M v u` agree on `b` for `u ∈ B`, then all `u`!
  have hM_sym : ∀ u v : W, M u v = M v u := by
    intro u v
    let Su : W →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => M x v - M v x
        map_add' := fun x y => by simp; abel
        map_smul' := fun c x => by simp [mul_sub] }
    have hSu0 : Su = 0 := by
      apply b.ext
      intro i
      simp only [LinearMap.zero_apply]
      dsimp [Su]
      rw [hb_val i, hM_basis i, ← hM_right_S i.1 (hBS i.2) v, sub_self]
    have h0 := LinearMap.congr_fun hSu0 u
    simpa [Su, sub_eq_zero] using h0
  -- Finally `M w w = 0` for all `w ∈ ⊤ = Submodule.span (ZMod 2) B`.
  have hM_alt : ∀ w : W, M w w = 0 := by
    intro w
    have hw : w ∈ Submodule.span (ZMod 2) B := by rw [htopB]; trivial
    refine Submodule.span_induction (p := fun x _ => M x x = 0)
      (fun x hx => by rw [hM_S x (hBS hx), hdiag x (hBS hx)])
      (by simp)
      (fun x y _ _ hx hy => by
        simp only [map_add, LinearMap.add_apply, hx, hy, zero_add, add_zero]
        rw [hM_sym y x, zmod2_add_self])
      (fun c x _ hx => by
        rcases zmod2_smul_cases c with rfl | rfl
        · simp
        · simpa using hx)
      hw
  exact ⟨⟨M, hM_alt⟩, hM_S⟩

/-- Hyperbolic-pair orthogonal splitting for a nondegenerate alternating `(ZMod 2)`-space of
positive dimension. -/
lemma hyperbolic_pair_step {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (ω : AltForm W) (hrad : ω.radical = ⊥) (hpos : 0 < Module.finrank (ZMod 2) W) :
    ∃ e f : W,
      e ≠ 0 ∧ f ≠ 0 ∧ e ≠ f ∧ ω.toFun e f = 1 ∧
      let P := Submodule.span (ZMod 2) ({e, f} : Set W)
      let Q := ω.subspaceOrth P
      Module.finrank (ZMod 2) P = 2 ∧
      Module.finrank (ZMod 2) Q + 2 = Module.finrank (ZMod 2) W ∧
      P ⊓ Q = ⊥ ∧ P ⊔ Q = ⊤ ∧ (ω.restrict Q).radical = ⊥ := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨e, he0⟩ := exists_ne (0 : W)
  have he_not_rad : e ∉ ω.radical := by
    rw [hrad, Submodule.mem_bot]
    exact he0
  rw [ω.mem_radical_iff] at he_not_rad
  push Not at he_not_rad
  obtain ⟨f, hef_ne⟩ := he_not_rad
  have hef1 : ω.toFun e f = 1 := by
    rcases zmod2_smul_cases (ω.toFun e f) with h0 | h1
    · exact absurd h0 hef_ne
    · exact h1
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hef1
    exact one_ne_zero hef1.symm
  have hef_ne_vec : e ≠ f := by
    rintro rfl
    rw [ω.alt e] at hef1
    exact one_ne_zero hef1.symm
  let P := Submodule.span (ZMod 2) ({e, f} : Set W)
  let Q := ω.subspaceOrth P
  have hP2 : Module.finrank (ZMod 2) P = 2 := finrank_span_pair_eq_two he0 hf0 hef_ne_vec
  -- Map `π : W →ₗ ZMod 2 × ZMod 2` given by `w ↦ (ω e w, ω f w)` is surjective with kernel `Q`.
  let π : W →ₗ[ZMod 2] (ZMod 2 × ZMod 2) := LinearMap.prod (ω.toFun e) (ω.toFun f)
  have hker_π : LinearMap.ker π = Q := by
    ext w
    change (ω.toFun e w, ω.toFun f w) = (0, 0) ↔ ∀ u ∈ P, ω.toFun u w = 0
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨hew, hfw⟩ u hu
      change u ∈ Submodule.span (ZMod 2) ({e, f} : Set W) at hu
      rw [mem_span_pair_zmod2] at hu
      rcases hu with hu | hu | hu | hu
      · rw [hu, map_zero, LinearMap.zero_apply]
      · rw [hu]; exact hew
      · rw [hu]; exact hfw
      · rw [hu, map_add, LinearMap.add_apply, hew, hfw, add_zero]
    · intro hall
      exact ⟨hall e (Submodule.subset_span (by simp)), hall f (Submodule.subset_span (by simp))⟩
  have hsurj_π : Function.Surjective π := by
    rintro ⟨a, b⟩
    refine ⟨b • e + a • f, ?_⟩
    have hfe1 : ω.toFun f e = 1 := by rw [ω.symm]; exact hef1
    ext <;> simp [π, ω.alt, hef1, hfe1]
  have hrng_π : Module.finrank (ZMod 2) (LinearMap.range π) = 2 := by
    rw [LinearMap.range_eq_top.mpr hsurj_π, finrank_top]
    simp [Module.finrank_prod, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [hrng_π, hker_π] at hrn
  have hPQ_bot : P ⊓ Q = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxP, hxQ⟩
    change ∀ u ∈ P, ω.toFun u x = 0 at hxQ
    have hxe := hxQ e (Submodule.subset_span (by simp))
    have hxf := hxQ f (Submodule.subset_span (by simp))
    change x ∈ Submodule.span (ZMod 2) ({e, f} : Set W) at hxP
    rw [mem_span_pair_zmod2] at hxP
    rcases hxP with rfl | rfl | rfl | rfl
    · rfl
    · rw [ω.symm, hef1] at hxf; exact absurd hxf one_ne_zero
    · rw [hef1] at hxe; exact absurd hxe one_ne_zero
    · simp only [map_add, ω.alt, hef1, zero_add] at hxe
      exact absurd hxe one_ne_zero
  have hPQ_top : P ⊔ Q = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hg := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [hPQ_bot, finrank_bot, add_zero, hP2] at hg
    omega
  have hQ_rad : (ω.restrict Q).radical = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    rw [AltForm.mem_restrict_radical_iff] at hq
    have hq_rad : (q : W) ∈ ω.radical := by
      rw [ω.mem_radical_iff]
      intro w
      have hw : w ∈ P ⊔ Q := by rw [hPQ_top]; trivial
      obtain ⟨p, hpP, q', hq'Q, rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add, ω.symm (q : W) p, q.2 p hpP, ω.symm (q : W) q', hq q' hq'Q, add_zero]
    rw [hrad, Submodule.mem_bot] at hq_rad
    exact Subtype.ext hq_rad
  exact ⟨e, f, he0, hf0, hef_ne_vec, hef1, hP2, by dsimp [Q, P] at hrn ⊢; omega, hPQ_bot, hPQ_top, hQ_rad⟩

/-- Every nondegenerate alternating `(ZMod 2)`-space has even dimension. -/
lemma even_finrank_of_radical_eq_bot :
    ∀ (k : ℕ) {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
      (ω : AltForm W),
      Module.finrank (ZMod 2) W = k → ω.radical = ⊥ → Even k
  | 0, _, _, _, _, _, _, _ => Even.zero
  | 1, W, _, _, _, ω, hdim, hrad => by
      obtain ⟨e, f, _, _, _, _, _, hQ, _, _, _⟩ :=
        hyperbolic_pair_step ω hrad (by omega)
      omega
  | k + 2, W, _, _, _, ω, hdim, hrad => by
      obtain ⟨e, f, _, _, _, _, _, hQ, _, _, hQrad⟩ :=
        hyperbolic_pair_step ω hrad (by omega)
      let P := Submodule.span (ZMod 2) ({e, f} : Set W)
      let Q := ω.subspaceOrth P
      have hk : Even k :=
        even_finrank_of_radical_eq_bot k (ω.restrict Q) (by dsimp [Q, P]; omega) hQrad
      exact hk.add (by decide : Even 2)

/-- The rank `finrank W - finrank ω.radical` of any alternating form over `ZMod 2` is even. -/
theorem even_finrank_sub_radical {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (ω : AltForm W) :
    Even (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) ω.radical) := by
  have hq := Submodule.finrank_quotient_add_finrank ω.radical
  have hsub : Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) ω.radical =
      Module.finrank (ZMod 2) (W ⧸ ω.radical) := by omega
  rw [hsub]
  exact even_finrank_of_radical_eq_bot _ (ω.descend ω.radical le_rfl) rfl
    (ω.descend_radical_eq_bot)

/-! ## Section 2: Explicit Symplectic Coordinate Isomorphisms in Dimensions `4` and `5` -/

def vecToBit4 (x : Fin 4 → ZMod 2) : Nat :=
  (x 0).val + 2 * (x 1).val + 4 * (x 2).val + 8 * (x 3).val

def bit4ToVec (n : Nat) : Fin 4 → ZMod 2 :=
  fun i => (((n >>> i.val) &&& 1 : Nat) : ZMod 2)

def vecToBit5 (x : Fin 5 → ZMod 2) : Nat :=
  (x 0).val + 2 * (x 1).val + 4 * (x 2).val + 8 * (x 3).val + 16 * (x 4).val

def bit5ToVec (n : Nat) : Fin 5 → ZMod 2 :=
  fun i => (((n >>> i.val) &&& 1 : Nat) : ZMod 2)

lemma vecToBit4_roundtrip :
    (∀ x : Fin 4 → ZMod 2, bit4ToVec (vecToBit4 x) = x) ∧
    (∀ k : Fin 16, vecToBit4 (bit4ToVec k.val) = k.val) ∧
    (∀ x y : Fin 4 → ZMod 2, vecToBit4 (x + y) = vecToBit4 x ^^^ vecToBit4 y) ∧
    vecToBit4 0 = 0 := by decide

lemma vecToBit5_roundtrip :
    (∀ x : Fin 5 → ZMod 2, bit5ToVec (vecToBit5 x) = x) ∧
    (∀ k : Fin 32, vecToBit5 (bit5ToVec k.val) = k.val) ∧
    (∀ x y : Fin 5 → ZMod 2, vecToBit5 (x + y) = vecToBit5 x ^^^ vecToBit5 y) ∧
    vecToBit5 0 = 0 := by decide

private lemma sympBit4_eq_std_form :
    ∀ x y : Fin 4 → ZMod 2,
      (x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2).val =
        sympBit4 (vecToBit4 x) (vecToBit4 y) := by decide

private lemma sympBit5_eq_shift_vecToBit4 :
    ∀ x : Fin 5 → ZMod 2,
      vecToBit4 (fun i : Fin 4 => x i.succ) = vecToBit5 x >>> 1 := by decide

/-- Every `4`-dimensional `(ZMod 2)`-space `(V₄, ω)` with `ω.radical = ⊥` is symplectically
isomorphic to `(Fin 4 → ZMod 2, sympBit4)`. -/
theorem equiv_fin4_sympBit4 {V₄ : Type*} [AddCommGroup V₄] [Module (ZMod 2) V₄] [Fintype V₄]
    (ω : AltForm V₄) (hdim : Module.finrank (ZMod 2) V₄ = 4) (hrad : ω.radical = ⊥) :
    ∃ φ : V₄ ≃ₗ[ZMod 2] (Fin 4 → ZMod 2),
      ∀ u v : V₄, (ω.toFun u v).val = sympBit4 (vecToBit4 (φ u)) (vecToBit4 (φ v)) := by
  obtain ⟨e₁, f₁, _, _, _, hef₁, hP2, hQdim, _, hPQ_top, hQrad⟩ :=
    hyperbolic_pair_step ω hrad (by omega)
  let P := Submodule.span (ZMod 2) ({e₁, f₁} : Set V₄)
  let Q := ω.subspaceOrth P
  have hQ2 : Module.finrank (ZMod 2) Q = 2 := by dsimp [Q, P]; omega
  obtain ⟨e₂, f₂, _, _, _, hef₂, hP'2, _, _, _, _⟩ :=
    hyperbolic_pair_step (ω.restrict Q) hQrad (by omega)
  let L : (Fin 4 → ZMod 2) →ₗ[ZMod 2] V₄ :=
    { toFun := fun x => x 0 • e₁ + x 1 • f₁ + x 2 • (e₂ : V₄) + x 3 • (f₂ : V₄)
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have hP'_top : Submodule.span (ZMod 2) ({e₂, f₂} : Set Q) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hP'2, hQ2]
  have he₁_rng : e₁ ∈ LinearMap.range L := ⟨Pi.single 0 1, by simp [L]⟩
  have hf₁_rng : f₁ ∈ LinearMap.range L := ⟨Pi.single 1 1, by simp [L]⟩
  have he₂_rng : (e₂ : V₄) ∈ LinearMap.range L := ⟨Pi.single 2 1, by simp [L]⟩
  have hf₂_rng : (f₂ : V₄) ∈ LinearMap.range L := ⟨Pi.single 3 1, by simp [L]⟩
  have hP_le : P ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    rintro z (rfl | rfl)
    · exact he₁_rng
    · exact hf₁_rng
  have hQ_le : Q ≤ LinearMap.range L := by
    intro z hz
    have hzQ : (⟨z, hz⟩ : Q) ∈ Submodule.span (ZMod 2) ({e₂, f₂} : Set Q) := by
      rw [hP'_top]; trivial
    rw [mem_span_pair_zmod2] at hzQ
    rcases hzQ with h0 | h1 | h2 | h3
    · have : z = 0 := congrArg Subtype.val h0
      rw [this]; exact Submodule.zero_mem _
    · have : z = e₂ := congrArg Subtype.val h1
      rw [this]; exact he₂_rng
    · have : z = f₂ := congrArg Subtype.val h2
      rw [this]; exact hf₂_rng
    · have : z = e₂ + f₂ := congrArg Subtype.val h3
      rw [this]; exact Submodule.add_mem _ he₂_rng hf₂_rng
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hPQ_top]
    exact sup_le hP_le hQ_le
  have hcard : Fintype.card (Fin 4 → ZMod 2) = Fintype.card V₄ := by
    rw [card_eq_two_pow_finrank V₄, hdim]
    simp [Fintype.card_pi, ZMod.card]
  have hbij : Function.Bijective L :=
    (Fintype.bijective_iff_surjective_and_card L).mpr ⟨hsurj, hcard⟩
  let ψ := LinearEquiv.ofBijective L hbij
  refine ⟨ψ.symm, ?_⟩
  intro u v
  obtain ⟨x, rfl⟩ : ∃ x, ψ x = u := ψ.surjective u
  obtain ⟨y, rfl⟩ : ∃ y, ψ y = v := ψ.surjective v
  rw [ψ.symm_apply_apply, ψ.symm_apply_apply]
  have he₁e₂ : ω.toFun e₁ e₂ = 0 := e₂.2 e₁ (Submodule.subset_span (by simp))
  have he₁f₂ : ω.toFun e₁ f₂ = 0 := f₂.2 e₁ (Submodule.subset_span (by simp))
  have hf₁e₂ : ω.toFun f₁ e₂ = 0 := e₂.2 f₁ (Submodule.subset_span (by simp))
  have hf₁f₂ : ω.toFun f₁ f₂ = 0 := f₂.2 f₁ (Submodule.subset_span (by simp))
  have hf₁e₁ : ω.toFun f₁ e₁ = 1 := by rw [ω.symm]; exact hef₁
  have he₂f₂ : ω.toFun e₂ f₂ = 1 := hef₂
  have hf₂e₂ : ω.toFun f₂ e₂ = 1 := by rw [ω.symm]; exact he₂f₂
  have he₂e₁ : ω.toFun e₂ e₁ = 0 := by rw [ω.symm]; exact he₁e₂
  have hf₂e₁ : ω.toFun f₂ e₁ = 0 := by rw [ω.symm]; exact he₁f₂
  have he₂f₁ : ω.toFun e₂ f₁ = 0 := by rw [ω.symm]; exact hf₁e₂
  have hf₂f₁ : ω.toFun f₂ f₁ = 0 := by rw [ω.symm]; exact hf₁f₂
  have hexp : ω.toFun (ψ x) (ψ y) = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 := by
    change ω.toFun (L x) (L y) = _
    dsimp [L]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ω.alt, hef₁, hf₁e₁, he₂f₂, hf₂e₂, he₁e₂, he₁f₂, hf₁e₂, hf₁f₂, he₂e₁, hf₂e₁, he₂f₁, hf₂f₁]
    ring
  rw [hexp, sympBit4_eq_std_form]

/-- Every `5`-dimensional `(ZMod 2)`-space `(F, ω)` whose radical is `Submodule.span (ZMod 2) {r}`
(`r ≠ 0`) is symplectically isomorphic to `(Fin 5 → ZMod 2, sympBit5)` via an isomorphism mapping
`r` to `Pi.single 0 1` (`bit = 1`). -/
theorem equiv_fin5_sympBit5 {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F]
    (ω : AltForm F) (hdim : Module.finrank (ZMod 2) F = 5)
    {r : F} (hr0 : r ≠ 0) (hrad : ω.radical = Submodule.span (ZMod 2) ({r} : Set F)) :
    ∃ ψ : F ≃ₗ[ZMod 2] (Fin 5 → ZMod 2),
      ψ r = Pi.single 0 1 ∧
      ∀ u v : F, (ω.toFun u v).val = sympBit5 (vecToBit5 (ψ u)) (vecToBit5 (ψ v)) := by
  have hrad_dim : Module.finrank (ZMod 2) ω.radical = 1 := by
    rw [hrad, finrank_span_singleton hr0]
  have hQ_dim : Module.finrank (ZMod 2) (F ⧸ ω.radical) = 4 := by
    have hq := Submodule.finrank_quotient_add_finrank ω.radical
    omega
  obtain ⟨φ₄, hφ₄⟩ := equiv_fin4_sympBit4 (ω.descend ω.radical le_rfl) hQ_dim
    ω.descend_radical_eq_bot
  obtain ⟨b₀, hb₀⟩ := Submodule.Quotient.mk_surjective ω.radical (φ₄.symm (Pi.single 0 1))
  obtain ⟨b₁, hb₁⟩ := Submodule.Quotient.mk_surjective ω.radical (φ₄.symm (Pi.single 1 1))
  obtain ⟨b₂, hb₂⟩ := Submodule.Quotient.mk_surjective ω.radical (φ₄.symm (Pi.single 2 1))
  obtain ⟨b₃, hb₃⟩ := Submodule.Quotient.mk_surjective ω.radical (φ₄.symm (Pi.single 3 1))
  let L₅ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] F :=
    { toFun := fun x => x 0 • r + x 1 • b₀ + x 2 • b₁ + x 3 • b₂ + x 4 • b₃
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have hmk_L₅ : ∀ x : Fin 5 → ZMod 2,
      φ₄ (Submodule.Quotient.mk (L₅ x)) = fun i : Fin 4 => x i.succ := by
    intro x
    have hr_mk : (Submodule.Quotient.mk r : F ⧸ ω.radical) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero, hrad]
      exact Submodule.subset_span (Set.mem_singleton r)
    change φ₄ (Submodule.Quotient.mk (x 0 • r + x 1 • b₀ + x 2 • b₁ + x 3 • b₂ + x 4 • b₃)) = _
    simp only [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, hr_mk, smul_zero, zero_add,
      hb₀, hb₁, hb₂, hb₃, map_add, map_smul, LinearEquiv.apply_symm_apply]
    ext j
    fin_cases j <;> simp
  have hsurj : Function.Surjective L₅ := by
    intro y
    let c : Fin 4 → ZMod 2 := φ₄ (Submodule.Quotient.mk y)
    let x₀ : Fin 5 → ZMod 2 := Fin.cons 0 c
    have hmk_eq : (Submodule.Quotient.mk (L₅ x₀) : F ⧸ ω.radical) = Submodule.Quotient.mk y := by
      apply φ₄.injective
      rw [hmk_L₅ x₀]
      ext i
      simp [x₀, c]
    have hdiff_rad : y - L₅ x₀ ∈ ω.radical := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hmk_eq, sub_self]
    rw [hrad, mem_span_singleton_zmod2] at hdiff_rad
    rcases hdiff_rad with h0 | hr_eq
    · exact ⟨x₀, (sub_eq_zero.mp h0).symm⟩
    · refine ⟨x₀ + Pi.single 0 1, ?_⟩
      rw [map_add]
      have hL0 : L₅ (Pi.single 0 1) = r := by simp [L₅]
      rw [hL0, ← hr_eq]
      abel
  have hcard : Fintype.card (Fin 5 → ZMod 2) = Fintype.card F := by
    rw [card_eq_two_pow_finrank F, hdim]
    simp [Fintype.card_pi, ZMod.card]
  have hbij : Function.Bijective L₅ :=
    (Fintype.bijective_iff_surjective_and_card L₅).mpr ⟨hsurj, hcard⟩
  let ξ := LinearEquiv.ofBijective L₅ hbij
  refine ⟨ξ.symm, ?_, ?_⟩
  · apply ξ.injective
    rw [ξ.apply_symm_apply]
    symm
    change L₅ (Pi.single 0 1) = r
    simp [L₅]
  · intro u v
    obtain ⟨x, rfl⟩ : ∃ x, ξ x = u := ξ.surjective u
    obtain ⟨y, rfl⟩ : ∃ y, ξ y = v := ξ.surjective v
    rw [ξ.symm_apply_apply, ξ.symm_apply_apply]
    have hdesc := hφ₄ (Submodule.Quotient.mk (L₅ x)) (Submodule.Quotient.mk (L₅ y))
    rw [ω.descend_mk ω.radical le_rfl (L₅ x) (L₅ y), hmk_L₅ x, hmk_L₅ y,
      sympBit5_eq_shift_vecToBit4 x, sympBit5_eq_shift_vecToBit4 y] at hdesc
    exact hdesc

/-! ## Section 3: Kurz Lemmas 5.1–5.6 and Theorem 5.7 (`|𝒳_H| ≥ 44` when `⟨𝒜'_H⟩ = H`) -/

lemma zmod2_eq_iff_zero_iff (a b : ZMod 2) : a = b ↔ (a = 0 ↔ b = 0) := by
  revert a b
  decide

/-- The unique `β`-flat `G(q)` of `𝒦` with focal point `q ∈ focalPoints 𝒦`. -/
noncomputable def betaFlatOfFocus {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {q : H} (hq : q ∈ focalPoints 𝒦) : Submodule (ZMod 2) H :=
  Classical.choose ((Finset.mem_filter.mp hq).2)

lemma betaFlatOfFocus_spec {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {q : H} (hq : q ∈ focalPoints 𝒦) :
    IsBetaFlatWithFocus 𝒦 (betaFlatOfFocus 𝒦 hq) q :=
  Classical.choose_spec ((Finset.mem_filter.mp hq).2)

/-- Unique linear form `φ : W →ₗ[ZMod 2] ZMod 2` with kernel `F` when `finrank F + 1 = finrank W`. -/
noncomputable def linearFormOfHyperplane {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] {F : Submodule (ZMod 2) W}
    (hcodim : Module.finrank (ZMod 2) F + 1 = Module.finrank (ZMod 2) W) :
    W →ₗ[ZMod 2] ZMod 2 :=
  have hQ1 : Module.finrank (ZMod 2) (W ⧸ F) = 1 := by
    have hq := Submodule.finrank_quotient_add_finrank F
    omega
  have hQ_card : Fintype.card (W ⧸ F) = 2 := by
    rw [card_eq_two_pow_finrank (W ⧸ F), hQ1, pow_one]
  have hQ_nt : Nontrivial (W ⧸ F) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let q₀ := Classical.choose (exists_ne (0 : W ⧸ F))
  have hq₀ : q₀ ≠ 0 := Classical.choose_spec (exists_ne (0 : W ⧸ F))
  have hspan_top : Submodule.span (ZMod 2) ({q₀} : Set (W ⧸ F)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hq₀, hQ1]
  let e : (ZMod 2) ≃ₗ[ZMod 2] (W ⧸ F) :=
    (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) (W ⧸ F) q₀ hq₀).trans
      (LinearEquiv.ofTop _ hspan_top)
  e.symm.toLinearMap.comp (Submodule.mkQ F)

lemma linearFormOfHyperplane_ker {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] {F : Submodule (ZMod 2) W}
    (hcodim : Module.finrank (ZMod 2) F + 1 = Module.finrank (ZMod 2) W) :
    LinearMap.ker (linearFormOfHyperplane hcodim) = F := by
  ext x
  simp only [linearFormOfHyperplane, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

/-- **Lemma 5.1**: For `q ∈ focalPoints 𝒦` and `r ≠ 0`, `r ∈ G(q)` iff `r = q` or `q` and `r` lie
on a common block of `𝒦`. -/
lemma mem_betaFlatOfFocus_iff {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [DecidableEq H] (𝒦 : HyperplaneSection H)
    {q : H} (hq : q ∈ focalPoints 𝒦) {r : H} (hr0 : r ≠ 0) :
    r ∈ betaFlatOfFocus 𝒦 hq ↔ r = q ∨ ∃ B ∈ 𝒦.blocks, q ∈ B ∧ r ∈ B := by
  have hβ := betaFlatOfFocus_spec 𝒦 hq
  by_cases hrq : r = q
  · subst hrq
    exact ⟨fun _ => Or.inl rfl, fun _ => hβ.2.2.1⟩
  · constructor
    · intro hrG
      obtain ⟨B, ⟨hBin, hrB⟩, _⟩ := betaFlat_exists_unique_innerBlock 𝒦 hβ hrG hr0 hrq
      obtain ⟨hBk, hBG⟩ := Finset.mem_filter.mp hBin
      exact Or.inr ⟨B, hBk, hβ.2.2.2 B hBk hBG, hrB⟩
    · rintro (rfl | ⟨B, hBk, hqB, hrB⟩)
      · exact absurd rfl hrq
      · exact block_le_betaFlat_of_mem_focus 𝒦 hβ hBk hqB hrB

/-- Number of hyperplanes of `W` (`finrank F + 1 = finrank W`) containing a subspace `R ≤ W` is at
most `2 ^ (finrank W - finrank R) - 1`. -/
lemma card_hyperplanes_containing_le {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] {n : ℕ} (hn : Module.finrank (ZMod 2) W = n + 1)
    (R : Submodule (ZMod 2) W) :
    (Finset.univ.filter (fun F : Submodule (ZMod 2) W =>
      Module.finrank (ZMod 2) F = n ∧ R ≤ F)).card ≤
      2 ^ (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) R) - 1 := by
  have hq := Submodule.finrank_quotient_add_finrank R
  have hQ_card : Fintype.card ((W ⧸ R) →ₗ[ZMod 2] ZMod 2) =
      2 ^ (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) R) := by
    rw [card_eq_two_pow_finrank ((W ⧸ R) →ₗ[ZMod 2] ZMod 2)]
    have hd : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (W ⧸ R)) =
        Module.finrank (ZMod 2) (W ⧸ R) := Subspace.dual_finrank_eq
    rw [hd]
    congr 1
    omega
  let D : Finset ((W ⧸ R) →ₗ[ZMod 2] ZMod 2) := Finset.univ.erase 0
  have hD : D.card = 2 ^ (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) R) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hQ_card]
  rw [← hD]
  -- Map each `F` (`finrank F = n`, `R ≤ F`) to `Submodule.liftQ R (linearFormOfHyperplane ...)`.
  apply Finset.card_le_card_of_injOn (fun (F : Submodule (ZMod 2) W) =>
    if hF : Module.finrank (ZMod 2) F = n ∧ R ≤ F then
      Submodule.liftQ R (linearFormOfHyperplane (by rw [hF.1, hn])) (by
        rw [linearFormOfHyperplane_ker]
        exact hF.2)
    else 0)
  · intro F hF
    have hFn : Module.finrank (ZMod 2) F = n ∧ R ≤ F := (Finset.mem_filter.mp hF).2
    simp only [hFn, and_self, ↓reduceDIte]
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0
    have hker_top : F = ⊤ := by
      rw [← linearFormOfHyperplane_ker (F := F) (by rw [hFn.1, hn]), eq_top_iff]
      intro x _
      rw [LinearMap.mem_ker]
      have h1 : Submodule.liftQ R (linearFormOfHyperplane (F := F) (by rw [hFn.1, hn]))
          (by rw [linearFormOfHyperplane_ker]; exact hFn.2) (Submodule.Quotient.mk x) = 0 := by
        rw [h0]; rfl
      exact h1
    rw [hker_top, finrank_top, hn] at hFn
    omega
  · intro F₁ hF₁ F₂ hF₂ heq
    have h1 : Module.finrank (ZMod 2) F₁ = n ∧ R ≤ F₁ := (Finset.mem_filter.mp hF₁).2
    have h2 : Module.finrank (ZMod 2) F₂ = n ∧ R ≤ F₂ := (Finset.mem_filter.mp hF₂).2
    simp only [h1, h2, and_self, ↓reduceDIte] at heq
    rw [← linearFormOfHyperplane_ker (F := F₁) (by rw [h1.1, hn]),
      ← linearFormOfHyperplane_ker (F := F₂) (by rw [h2.1, hn])]
    ext x
    simp only [LinearMap.mem_ker]
    have hx : linearFormOfHyperplane (F := F₁) (by rw [h1.1, hn]) x =
        linearFormOfHyperplane (F := F₂) (by rw [h2.1, hn]) x :=
      LinearMap.congr_fun heq (Submodule.Quotient.mk x)
    rw [hx]

/-- **Lemma 5.3**: If `focalPoints 𝒦` spans `H`, there exists an alternating form `ω : AltForm H`
with `ω.orth q = G(q)` for all `q ∈ focalPoints 𝒦`; moreover, if `(nonFocalPoints 𝒦).card ≤ 47`,
then `ω.radical = ⊥`. -/
theorem exists_nondegenerate_polarity_of_span_top {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H)
    (hspan : Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H) = ⊤)
    (hle47 : (nonFocalPoints 𝒦).card ≤ 47) :
    ∃ ω : AltForm H,
      ω.radical = ⊥ ∧
      ∀ q (hq : q ∈ focalPoints 𝒦), ω.orth q = betaFlatOfFocus 𝒦 hq := by
  let S : Set H := (focalPoints 𝒦 : Set H)
  let a : ∀ q ∈ S, (H →ₗ[ZMod 2] ZMod 2) := fun q hq =>
    linearFormOfHyperplane (F := betaFlatOfFocus 𝒦 hq) (by
      rw [(betaFlatOfFocus_spec 𝒦 hq).1, 𝒦.dim_eq_six])
  have ha_ker : ∀ q (hq : q ∈ focalPoints 𝒦), LinearMap.ker (a q hq) = betaFlatOfFocus 𝒦 hq :=
    fun q hq => linearFormOfHyperplane_ker _
  have hdiag : ∀ q (hq : q ∈ S), a q hq q = 0 := by
    intro q hq
    rw [← LinearMap.mem_ker, ha_ker q hq]
    exact (betaFlatOfFocus_spec 𝒦 hq).2.2.1
  have hsym : ∀ q (hq : q ∈ S) r (hr : r ∈ S), a q hq r = a r hr q := by
    intro q hq r hr
    rw [zmod2_eq_iff_zero_iff, ← LinearMap.mem_ker, ← LinearMap.mem_ker,
      ha_ker q hq, ha_ker r hr]
    have hq0 : q ≠ 0 := (betaFlatOfFocus_spec 𝒦 hq).2.1
    have hr0 : r ≠ 0 := (betaFlatOfFocus_spec 𝒦 hr).2.1
    rw [mem_betaFlatOfFocus_iff 𝒦 hq hr0, mem_betaFlatOfFocus_iff 𝒦 hr hq0]
    constructor
    · rintro (rfl | ⟨B, hBk, hqB, hrB⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨B, hBk, hrB, hqB⟩
    · rintro (rfl | ⟨B, hBk, hrB, hqB⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨B, hBk, hqB, hrB⟩
  obtain ⟨ω, hω⟩ := exists_altForm_of_spanning_symmetric_forms S hspan a hdiag hsym
  have horth : ∀ q (hq : q ∈ focalPoints 𝒦), ω.orth q = betaFlatOfFocus 𝒦 hq := by
    intro q hq
    dsimp [AltForm.orth]
    rw [hω q hq, ha_ker q hq]
  refine ⟨ω, ?_, horth⟩
  -- Bound `finrank ω.radical` via `even_finrank_sub_radical` and `card_hyperplanes_containing_le`.
  have hsum63 := card_nonFocalPoints_add_card_focalPoints 𝒦
  have hfoc16 : 16 ≤ (focalPoints 𝒦).card := by omega
  have heven := even_finrank_sub_radical ω
  rw [𝒦.dim_eq_six] at heven
  have hrad_le6 : Module.finrank (ZMod 2) ω.radical ≤ 6 := by
    rw [← 𝒦.dim_eq_six]
    exact Submodule.finrank_le ω.radical
  -- Every `q ∈ focalPoints 𝒦` gives a distinct `5`-subspace `betaFlatOfFocus 𝒦 hq` containing `ω.radical`!
  have hrad_sub_G : ∀ q (hq : q ∈ focalPoints 𝒦), ω.radical ≤ betaFlatOfFocus 𝒦 hq := by
    intro q hq r hr
    rw [← horth q hq, AltForm.orth, LinearMap.mem_ker, ω.symm]
    exact (ω.mem_radical_iff.mp hr) q
  have hcard_foc_le : (focalPoints 𝒦).card ≤
      2 ^ (6 - Module.finrank (ZMod 2) ω.radical) - 1 := by
    calc (focalPoints 𝒦).card
        ≤ (Finset.univ.filter (fun F : Submodule (ZMod 2) H =>
            Module.finrank (ZMod 2) F = 5 ∧ ω.radical ≤ F)).card := by
          apply Finset.card_le_card_of_injOn (fun q =>
            if hq : q ∈ focalPoints 𝒦 then betaFlatOfFocus 𝒦 hq else ⊥)
          · intro q hq
            simp only [Finset.mem_coe] at hq
            simp only [hq, ↓reduceDIte]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (betaFlatOfFocus_spec 𝒦 hq).1, hrad_sub_G q hq⟩
          · intro q₁ hq₁ q₂ hq₂ heq
            simp only [Finset.mem_coe] at hq₁ hq₂
            simp only [hq₁, hq₂, ↓reduceDIte] at heq
            have hs₁ := betaFlatOfFocus_spec 𝒦 hq₁
            have hs₂ := betaFlatOfFocus_spec 𝒦 hq₂
            rw [heq] at hs₁
            exact betaFlat_focus_unique 𝒦 hs₁ hs₂
      _ ≤ 2 ^ (Module.finrank (ZMod 2) H - Module.finrank (ZMod 2) ω.radical) - 1 :=
          card_hyperplanes_containing_le 𝒦.dim_eq_six ω.radical
      _ = 2 ^ (6 - Module.finrank (ZMod 2) ω.radical) - 1 := by rw [𝒦.dim_eq_six]
  -- If `1 ≤ finrank ω.radical`, since `Even (6 - finrank ω.radical)` and `finrank ω.radical ≤ 6`,
  -- `finrank ω.radical ≥ 2`, so `2 ^ (6 - finrank ω.radical) - 1 ≤ 2 ^ 4 - 1 = 15 < 16`, contradiction!
  have hrad_dim0 : Module.finrank (ZMod 2) ω.radical = 0 := by
    obtain ⟨m, hm⟩ := heven
    have h2 : 2 ^ (6 - Module.finrank (ZMod 2) ω.radical) ≥ 17 := by omega
    -- `2 ^ 4 = 16 < 17`, so `6 - finrank ω.radical ≥ 5`, and being even `= 2 * m ≤ 6`, it must be `6`!
    have hgt4 : 4 < 6 - Module.finrank (ZMod 2) ω.radical := by
      by_contra hle4
      push Not at hle4
      have hp : 2 ^ (6 - Module.finrank (ZMod 2) ω.radical) ≤ 2 ^ 4 :=
        Nat.pow_le_pow_right (by decide) hle4
      omega
    omega
  exact Submodule.finrank_eq_zero.mp hrad_dim0

/-- A subspace `U ≤ H` is totally isotropic under `ω` if `ω` vanishes identically on `U × U`. -/
def IsTotallyIsotropic {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ω : AltForm W) (U : Submodule (ZMod 2) W) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ω.toFun x y = 0

/-- **Lemma 5.4**: If `ω` is a polarity carried by `𝒦` (`ω.orth q = G(q)` for all `q ∈ 𝒜'_H`),
every non-TI block `B ∈ 𝒦.blocks` contains at most `1` point of `focalPoints 𝒦` and at least `6`
points of `nonFocalPoints 𝒦`. -/
lemma nonTI_block_focal_le_one_and_nonFocal_ge_six {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H) (ω : AltForm H)
    (horth : ∀ q (hq : q ∈ focalPoints 𝒦), ω.orth q = betaFlatOfFocus 𝒦 hq)
    {B : Submodule (ZMod 2) H} (hB : B ∈ 𝒦.blocks) (hnTI : ¬ IsTotallyIsotropic ω B) :
    ((focalPoints 𝒦).filter (· ∈ B)).card ≤ 1 ∧
    6 ≤ ((nonFocalPoints 𝒦).filter (· ∈ B)).card := by
  have hB3 : Module.finrank (ZMod 2) B = 3 := 𝒦.block_finrank B hB
  let ωB := ω.restrict B
  have hev := even_finrank_sub_radical ωB
  rw [hB3] at hev
  have hrad_le3 : Module.finrank (ZMod 2) ωB.radical ≤ 3 := by
    rw [← hB3]; exact Submodule.finrank_le ωB.radical
  have hrad_ne3 : Module.finrank (ZMod 2) ωB.radical ≠ 3 := by
    intro h3
    have htop : ωB.radical = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h3, hB3])
    apply hnTI
    intro x hx y hy
    have hmem : (⟨x, hx⟩ : B) ∈ ωB.radical := by rw [htop]; trivial
    exact (ωB.mem_radical_iff.mp hmem) ⟨y, hy⟩
  have hrad1 : Module.finrank (ZMod 2) ωB.radical ≤ 1 := by
    obtain ⟨m, hm⟩ := hev
    omega
  have hfoc_le1 : ((focalPoints 𝒦).filter (· ∈ B)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro q₁ hq₁ q₂ hq₂
    obtain ⟨hq₁f, hq₁B⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂f, hq₂B⟩ := Finset.mem_filter.mp hq₂
    have h1_rad : (⟨q₁, hq₁B⟩ : B) ∈ ωB.radical := by
      rw [ω.mem_restrict_radical_iff, AltForm.mem_subspaceOrth]
      intro u huB
      rw [ω.symm]
      have hB_le : B ≤ ω.orth q₁ := by
        rw [horth q₁ hq₁f]
        exact block_le_betaFlat_of_mem_focus 𝒦 (betaFlatOfFocus_spec 𝒦 hq₁f) hB hq₁B
      exact hB_le huB
    have h2_rad : (⟨q₂, hq₂B⟩ : B) ∈ ωB.radical := by
      rw [ω.mem_restrict_radical_iff, AltForm.mem_subspaceOrth]
      intro u huB
      rw [ω.symm]
      have hB_le : B ≤ ω.orth q₂ := by
        rw [horth q₂ hq₂f]
        exact block_le_betaFlat_of_mem_focus 𝒦 (betaFlatOfFocus_spec 𝒦 hq₂f) hB hq₂B
      exact hB_le huB
    have h10 : (⟨q₁, hq₁B⟩ : B) ≠ 0 := fun h =>
      (betaFlatOfFocus_spec 𝒦 hq₁f).2.1 (congrArg Subtype.val h)
    have h20 : (⟨q₂, hq₂B⟩ : B) ≠ 0 := fun h =>
      (betaFlatOfFocus_spec 𝒦 hq₂f).2.1 (congrArg Subtype.val h)
    exact congrArg Subtype.val (eq_of_finrank_le_one_of_ne_zero hrad1 h1_rad h2_rad h10 h20)
  have hsum7 : ((focalPoints 𝒦).filter (· ∈ B)).card +
      ((nonFocalPoints 𝒦).filter (· ∈ B)).card = 7 := by
    have hu : (focalPoints 𝒦).filter (· ∈ B) ∪ (nonFocalPoints 𝒦).filter (· ∈ B) =
        (Finset.univ.erase (0 : H)).filter (· ∈ B) := by
      rw [← Finset.filter_union]
      congr 1
      exact Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hd : Disjoint ((focalPoints 𝒦).filter (· ∈ B)) ((nonFocalPoints 𝒦).filter (· ∈ B)) :=
      Finset.disjoint_filter_filter Finset.disjoint_sdiff
    rw [← Finset.card_union_of_disjoint hd, hu, card_submodule_nonzero B, hB3]
    rfl
  exact ⟨hfoc_le1, by omega⟩

/-- For a nondegenerate alternating form `ω` (`ω.radical = ⊥`) on a finite-dimensional `(ZMod 2)`-space,
`finrank (ω.subspaceOrth U) + finrank U = finrank W`. -/
lemma finrank_subspaceOrth_add_finrank {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] (ω : AltForm W) (hrad : ω.radical = ⊥) (U : Submodule (ZMod 2) W) :
    Module.finrank (ZMod 2) (ω.subspaceOrth U) + Module.finrank (ZMod 2) U =
      Module.finrank (ZMod 2) W := by
  let Φ : W →ₗ[ZMod 2] Module.Dual (ZMod 2) U :=
    { toFun := fun w => (ω.toFun w).comp U.subtype
      map_add' := fun x y => by ext u; simp
      map_smul' := fun c x => by ext u; simp }
  have hΦ_apply : ∀ (w : W) (u : U), Φ w u = ω.toFun w u.1 := fun _ _ => rfl
  have hker : LinearMap.ker Φ = ω.subspaceOrth U := by
    ext w
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, hΦ_apply, LinearMap.zero_apply,
      AltForm.mem_subspaceOrth]
    constructor
    · intro h u hu
      rw [ω.symm]
      exact h ⟨u, hu⟩
    · intro h ⟨u, hu⟩
      rw [ω.symm]
      exact h u hu
  have hω_inj : Function.Injective ω.toFun := LinearMap.ker_eq_bot.mp hrad
  have hω_bij : Function.Bijective ω.toFun := by
    refine (Fintype.bijective_iff_injective_and_card ω.toFun).mpr ⟨hω_inj, ?_⟩
    rw [card_eq_two_pow_finrank W, card_eq_two_pow_finrank (W →ₗ[ZMod 2] ZMod 2)]
    congr 1
    exact Subspace.dual_finrank_eq.symm
  have hsurj : Function.Surjective Φ := by
    intro f
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    obtain ⟨w, rfl⟩ := hω_bij.2 g
    exact ⟨w, hg⟩
  have hrng : Module.finrank (ZMod 2) (LinearMap.range Φ) = Module.finrank (ZMod 2) U := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    exact Subspace.dual_finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrng, hker] at hrn
  omega

/-- Off-diagonal symmetric sum of even naturals is divisible by `4`. -/
lemma four_dvd_sum_erase_symm_even {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α → ℕ)
    (hsym : ∀ x y : α, f x y = f y x)
    (heven : ∀ x y : α, 2 ∣ f x y) :
    4 ∣ ∑ x ∈ s, ∑ y ∈ s.erase x, f x y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      have hinner :
          ∑ x ∈ s, ∑ y ∈ (insert a s).erase x, f x y =
            (∑ x ∈ s, f x a) + ∑ x ∈ s, ∑ y ∈ s.erase x, f x y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hxa : x ≠ a := fun h => ha (h ▸ hx)
        have ha_not : a ∉ s.erase x := fun h => ha (Finset.mem_of_mem_erase h)
        rw [Finset.erase_insert_of_ne hxa.symm, Finset.sum_insert ha_not]
      rw [hinner, ← add_assoc]
      refine Nat.dvd_add ?_ ih
      have hpair : (∑ y ∈ s, f a y) + (∑ x ∈ s, f x a) = ∑ y ∈ s, 2 * f a y := by
        have h2 : ∑ x ∈ s, f x a = ∑ y ∈ s, f a y :=
          Finset.sum_congr rfl (fun y _ => hsym y a)
        rw [h2, ← two_mul, Finset.mul_sum]
      rw [hpair]
      refine Finset.dvd_sum (fun y _ => ?_)
      obtain ⟨k, hk⟩ := heven a y
      refine ⟨k, ?_⟩
      omega

/-- Sum of `(ω₄ x y).val` as `y` ranges over the `3` nonzero vectors of a `2`-subspace `M`:
equals `0` when `M ≤ ω₄.orth x`, and `2` otherwise. -/
private lemma altForm_sum_two_subspace_val {V₄ : Type*} [AddCommGroup V₄] [Module (ZMod 2) V₄]
    [Fintype V₄] [DecidableEq V₄]
    (ω₄ : AltForm V₄) {M : Submodule (ZMod 2) V₄} (hM2 : Module.finrank (ZMod 2) M = 2) (x : V₄) :
    (M ≤ ω₄.orth x ∧
      ∑ y ∈ (Finset.univ.erase (0 : V₄)).filter (· ∈ M), (ω₄.toFun x y).val = 0) ∨
    (¬ M ≤ ω₄.orth x ∧
      ∑ y ∈ (Finset.univ.erase (0 : V₄)).filter (· ∈ M), (ω₄.toFun x y).val = 2) := by
  let L := (Finset.univ.erase (0 : V₄)).filter (· ∈ M)
  by_cases hle : M ≤ ω₄.orth x
  · refine Or.inl ⟨hle, Finset.sum_eq_zero (fun y hy => ?_)⟩
    have hyM : y ∈ M := (Finset.mem_filter.mp hy).2
    have h0 : ω₄.toFun x y = 0 := hle hyM
    simp [h0]
  · refine Or.inr ⟨hle, ?_⟩
    let φ : M →ₗ[ZMod 2] ZMod 2 := (ω₄.toFun x).comp M.subtype
    have hsurj : Function.Surjective φ := by
      have hnot : ∃ y ∈ M, ω₄.toFun x y ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hle (fun y hy => hall y hy)
      obtain ⟨y₀, hy₀M, hy₀1⟩ := hnot
      intro c
      rcases zmod2_smul_cases c with rfl | rfl
      · exact ⟨0, map_zero φ⟩
      · refine ⟨⟨y₀, hy₀M⟩, ?_⟩
        dsimp [φ]
        rcases zmod2_smul_cases (ω₄.toFun x y₀) with h0 | h1
        · exact absurd h0 hy₀1
        · exact h1
    have hrng1 : Module.finrank (ZMod 2) (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
      exact Module.finrank_self (ZMod 2)
    have hker1 : Module.finrank (ZMod 2) (LinearMap.ker φ) = 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [hrng1, hM2] at hrn
      omega
    have hmap_eq : (LinearMap.ker φ).map M.subtype = M ⊓ ω₄.orth x := by
      ext z
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
        AltForm.orth, φ, LinearMap.comp_apply]
      constructor
      · rintro ⟨⟨w, hwM⟩, hw0, rfl⟩
        exact ⟨hwM, hw0⟩
      · rintro ⟨hzM, hz0⟩
        exact ⟨⟨z, hzM⟩, hz0, rfl⟩
    have hinf1 : Module.finrank (ZMod 2) (M ⊓ ω₄.orth x : Submodule (ZMod 2) V₄) = 1 := by
      rw [← hmap_eq, Submodule.finrank_map_subtype_eq]
      exact hker1
    have hL_card : L.card = 3 := by
      dsimp [L]
      rw [card_submodule_nonzero M, hM2]
      rfl
    let L₀ := L.filter (fun y => ω₄.toFun x y = 0)
    let L₁ := L.filter (fun y => ¬ ω₄.toFun x y = 0)
    have hL₀_eq : L₀ = (Finset.univ.erase (0 : V₄)).filter
        (· ∈ (M ⊓ ω₄.orth x : Submodule (ZMod 2) V₄)) := by
      ext y
      simp [L₀, L, AltForm.orth, and_assoc]
    have hL₀_card : L₀.card = 1 := by
      rw [hL₀_eq, card_submodule_nonzero (M ⊓ ω₄.orth x), hinf1]
      rfl
    have hL_part : L₀.card + L₁.card = L.card :=
      Finset.card_filter_add_card_filter_not (s := L) _
    have hL₁_card : L₁.card = 2 := by omega
    have hL_union : L = L₀ ∪ L₁ := by
      ext y
      simp only [L₀, L₁, Finset.mem_union, Finset.mem_filter]
      tauto
    have hL_disj : Disjoint L₀ L₁ :=
      Finset.disjoint_filter.mpr (fun _ _ h0 h1 => h1 h0)
    change ∑ y ∈ L, (ω₄.toFun x y).val = 2
    rw [hL_union, Finset.sum_union hL_disj]
    have hs0 : ∑ y ∈ L₀, (ω₄.toFun x y).val = 0 :=
      Finset.sum_eq_zero (fun y hy => by rw [(Finset.mem_filter.mp hy).2]; rfl)
    have hs1 : ∑ y ∈ L₁, (ω₄.toFun x y).val = 2 := by
      calc ∑ y ∈ L₁, (ω₄.toFun x y).val
          = ∑ _y ∈ L₁, 1 := Finset.sum_congr rfl (fun y hy => by
              have hne : ω₄.toFun x y ≠ 0 := (Finset.mem_filter.mp hy).2
              rcases zmod2_smul_cases (ω₄.toFun x y) with h0 | h1
              · exact absurd h0 hne
              · rw [h1]; rfl)
        _ = L₁.card := by simp
        _ = 2 := hL₁_card
    omega

/-- Total sum `∑_{x ≠ 0} ∑_{y ≠ 0} (ω₄ x y).val = 120` on any nondegenerate `4`-dimensional
alternating `(ZMod 2)`-space. -/
private lemma altForm_sum_four_space_val {V₄ : Type*} [AddCommGroup V₄] [Module (ZMod 2) V₄]
    [Fintype V₄] [DecidableEq V₄]
    (ω₄ : AltForm V₄) (hdim : Module.finrank (ZMod 2) V₄ = 4) (hrad : ω₄.radical = ⊥) :
    ∑ x ∈ Finset.univ.erase (0 : V₄), ∑ y ∈ Finset.univ.erase (0 : V₄),
      (ω₄.toFun x y).val = 120 := by
  let S := Finset.univ.erase (0 : V₄)
  have hS_card : S.card = 15 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      card_eq_two_pow_finrank V₄, hdim]
    rfl
  calc ∑ x ∈ S, ∑ y ∈ S, (ω₄.toFun x y).val
      = ∑ _x ∈ S, 8 := Finset.sum_congr rfl (fun x hx => by
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
          have horth3 : Module.finrank (ZMod 2) (ω₄.orth x) = 3 := by
            have h1 := finrank_subspaceOrth_add_finrank ω₄ hrad
              (Submodule.span (ZMod 2) ({x} : Set V₄))
            have hsub : ω₄.subspaceOrth (Submodule.span (ZMod 2) ({x} : Set V₄)) = ω₄.orth x := by
              ext y
              simp only [AltForm.mem_subspaceOrth, mem_span_singleton_zmod2, AltForm.orth,
                LinearMap.mem_ker]
              constructor
              · intro h
                exact h x (Or.inr rfl)
              · rintro h u (rfl | rfl)
                · simp
                · exact h
            rw [hsub, finrank_span_singleton hx0, hdim] at h1
            omega
          let S₀ := S.filter (fun y => ω₄.toFun x y = 0)
          let S₁ := S.filter (fun y => ¬ ω₄.toFun x y = 0)
          have hS₀_card : S₀.card = 7 := by
            have heq : S₀ = (Finset.univ.erase (0 : V₄)).filter (· ∈ ω₄.orth x) := by
              ext y; simp [S₀, S, AltForm.orth]
            rw [heq, card_submodule_nonzero (ω₄.orth x), horth3]
            rfl
          have hpart : S₀.card + S₁.card = S.card :=
            Finset.card_filter_add_card_filter_not (s := S) _
          have hS₁_card : S₁.card = 8 := by omega
          have hunion : S = S₀ ∪ S₁ := by
            ext y; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]; tauto
          have hdisj : Disjoint S₀ S₁ :=
            Finset.disjoint_filter.mpr (fun _ _ h0 h1 => h1 h0)
          rw [hunion, Finset.sum_union hdisj]
          have hs0 : ∑ y ∈ S₀, (ω₄.toFun x y).val = 0 :=
            Finset.sum_eq_zero (fun y hy => by rw [(Finset.mem_filter.mp hy).2]; rfl)
          have hs1 : ∑ y ∈ S₁, (ω₄.toFun x y).val = 8 := by
            calc ∑ y ∈ S₁, (ω₄.toFun x y).val
                = ∑ _y ∈ S₁, 1 := Finset.sum_congr rfl (fun y hy => by
                    have hne := (Finset.mem_filter.mp hy).2
                    rcases zmod2_smul_cases (ω₄.toFun x y) with h0 | h1
                    · exact absurd h0 hne
                    · rw [h1]; rfl)
              _ = S₁.card := by simp
              _ = 8 := hS₁_card
          omega)
    _ = S.card * 8 := by simp
    _ = 120 := by rw [hS_card]

/-- **Lemma 5.5**: Under a nondegenerate polarity `ω` carried by `𝒦`, for every `q ∈ focalPoints 𝒦`
the number of non-TI blocks of `𝒦` passing through `q` is even (`0, 2,` or `4`). -/
theorem even_nonTI_blocks_through_focalPoint {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H) (ω : AltForm H) (hrad : ω.radical = ⊥)
    (horth : ∀ q (hq : q ∈ focalPoints 𝒦), ω.orth q = betaFlatOfFocus 𝒦 hq)
    {q : H} (hq : q ∈ focalPoints 𝒦) :
    Even ((𝒦.blocks.filter (fun B => q ∈ B ∧ ¬ IsTotallyIsotropic ω B)).card) := by
  let G := betaFlatOfFocus 𝒦 hq
  have hβ := betaFlatOfFocus_spec 𝒦 hq
  have hG5 : Module.finrank (ZMod 2) G = 5 := hβ.1
  have hq0 : q ≠ 0 := hβ.2.1
  have hqG : q ∈ G := hβ.2.2.1
  let ωG := ω.restrict G
  let qG : G := ⟨q, hqG⟩
  have hqG0 : qG ≠ 0 := fun h => hq0 (congrArg Subtype.val h)
  have hqG_rad : qG ∈ ωG.radical := by
    rw [ω.mem_restrict_radical_iff, AltForm.mem_subspaceOrth]
    intro u huG
    rw [ω.symm]
    have hG_eq : ω.orth q = G := horth q hq
    rw [← hG_eq] at huG
    exact huG
  have hradG_dim : Module.finrank (ZMod 2) ωG.radical = 1 := by
    have hge : 1 ≤ Module.finrank (ZMod 2) ωG.radical := by
      rw [← finrank_span_singleton (K := ZMod 2) hqG0]
      exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem qG ωG.radical).mpr hqG_rad)
    have hle : Module.finrank (ZMod 2) ωG.radical ≤ 1 := by
      have hmap_le : ωG.radical.map G.subtype ≤ ω.subspaceOrth G := by
        rintro _ ⟨u, hu, rfl⟩
        exact (ω.mem_restrict_radical_iff G u).mp hu
      have h1 := finrank_subspaceOrth_add_finrank ω hrad G
      rw [hG5, 𝒦.dim_eq_six] at h1
      calc Module.finrank (ZMod 2) ωG.radical
          = Module.finrank (ZMod 2) (ωG.radical.map G.subtype) :=
              (Submodule.finrank_map_subtype_eq G ωG.radical).symm
        _ ≤ Module.finrank (ZMod 2) (ω.subspaceOrth G) := Submodule.finrank_mono hmap_le
        _ = 1 := by omega
    omega
  have hradG_eq : ωG.radical = Submodule.span (ZMod 2) ({qG} : Set G) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem qG ωG.radical).mpr hqG_rad)
    rw [finrank_span_singleton (K := ZMod 2) hqG0, hradG_dim]
  let Pq := ωG.radical
  let ω₄ := ωG.descend Pq le_rfl
  have hV₄_dim : Module.finrank (ZMod 2) (G ⧸ Pq) = 4 := by
    have hq_dim := Submodule.finrank_quotient_add_finrank Pq
    dsimp [Pq] at hq_dim ⊢
    omega
  have hω₄_rad : ω₄.radical = ⊥ := ωG.descend_radical_eq_bot
  let Bq := 𝒦.blocks.filter (fun B => q ∈ B)
  have hBq5 : Bq.card = 5 := 𝒦.five_blocks_through_point q hq0
  let M_of : Submodule (ZMod 2) H → Submodule (ZMod 2) (G ⧸ Pq) :=
    fun B => (B.comap G.subtype).map (Submodule.mkQ Pq)
  let piece : Submodule (ZMod 2) H → Finset (G ⧸ Pq) :=
    fun B => (Finset.univ.erase (0 : G ⧸ Pq)).filter (· ∈ M_of B)
  have hM_dim2 : ∀ B ∈ Bq, Module.finrank (ZMod 2) (M_of B) = 2 := by
    intro B hB
    obtain ⟨hBk, hqB⟩ := Finset.mem_filter.mp hB
    have hBG : B ≤ G := block_le_betaFlat_of_mem_focus 𝒦 hβ hBk hqB
    let B' := B.comap G.subtype
    have hB'3 : Module.finrank (ZMod 2) B' = 3 := by
      rw [LinearEquiv.finrank_eq (comapSubtypeLinearEquiv hBG), 𝒦.block_finrank B hBk]
    have hPq_le : Pq ≤ B' := by
      change ωG.radical ≤ B'
      rw [hradG_eq, Submodule.span_singleton_le_iff_mem]
      exact hqB
    let f : B' →ₗ[ZMod 2] (G ⧸ Pq) := (Submodule.mkQ Pq).comp B'.subtype
    have hrng : LinearMap.range f = M_of B := by
      ext z
      simp [f, M_of, B']
    have hker : LinearMap.ker f = Pq.comap B'.subtype := by
      ext u
      simp [f, Submodule.Quotient.mk_eq_zero]
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker f) = 1 := by
      rw [hker, LinearEquiv.finrank_eq (comapSubtypeLinearEquiv hPq_le)]
      exact hradG_dim
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrng, hker_dim, hB'3] at hrn
    omega
  have hpiece_card : ∀ B ∈ Bq, (piece B).card = 3 := by
    intro B hB
    dsimp [piece]
    rw [card_submodule_nonzero (M_of B), hM_dim2 B hB]
    rfl
  have hdisj : (Bq : Set (Submodule (ZMod 2) H)).PairwiseDisjoint piece := by
    intro B₁ hB₁ B₂ hB₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨hz_er, hzM₁⟩ := Finset.mem_filter.mp hz₁
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz_er).1
    have hzM₂ : z ∈ M_of B₂ := (Finset.mem_filter.mp hz₂).2
    obtain ⟨u₁, hu₁B₁, rfl⟩ := Submodule.mem_map.mp hzM₁
    obtain ⟨u₂, hu₂B₂, hmk_eq⟩ := Submodule.mem_map.mp hzM₂
    have hdiff : u₁ - u₂ ∈ Pq := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
      change Pq.mkQ u₁ - Pq.mkQ u₂ = 0
      rw [hmk_eq, sub_self]
    obtain ⟨hB₂k, hqB₂⟩ := Finset.mem_filter.mp hB₂
    have hPq_B₂ : Pq ≤ B₂.comap G.subtype := by
      change ωG.radical ≤ B₂.comap G.subtype
      rw [hradG_eq, Submodule.span_singleton_le_iff_mem]
      exact hqB₂
    have hu₁B₂ : u₁ ∈ B₂.comap G.subtype := by
      have h1 : u₁ = (u₁ - u₂) + u₂ := by abel
      rw [h1]
      exact Submodule.add_mem _ (hPq_B₂ hdiff) hu₂B₂
    obtain ⟨hB₁k, hqB₁⟩ := Finset.mem_filter.mp hB₁
    have hu₁_inf : (u₁ : H) ∈ B₁ ⊓ B₂ := ⟨hu₁B₁, hu₁B₂⟩
    have hinf1 : Module.finrank (ZMod 2) (B₁ ⊓ B₂ : Submodule (ZMod 2) H) ≤ 1 :=
      𝒦.line_at_most_one_block B₁ hB₁k B₂ hB₂k hne
    have hq_inf : q ∈ B₁ ⊓ B₂ := ⟨hqB₁, hqB₂⟩
    have hu₁0_or_q : (u₁ : H) = 0 ∨ (u₁ : H) = q := by
      by_cases hu0 : (u₁ : H) = 0
      · exact Or.inl hu0
      · exact Or.inr (eq_of_finrank_le_one_of_ne_zero hinf1 hu₁_inf hq_inf hu0 hq0)
    apply hz0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change u₁ ∈ ωG.radical
    rw [hradG_eq, mem_span_singleton_zmod2]
    rcases hu₁0_or_q with h0 | hqe
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext hqe)
  have hU_eq : Bq.biUnion piece = Finset.univ.erase (0 : G ⧸ Pq) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨B, _, hzB⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp hzB).1
    · rw [Finset.card_biUnion hdisj]
      have h15 : (Finset.univ.erase (0 : G ⧸ Pq)).card = 15 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
          card_eq_two_pow_finrank (G ⧸ Pq), hV₄_dim]
        rfl
      have hsum15 : ∑ B ∈ Bq, (piece B).card = 15 := by
        calc ∑ B ∈ Bq, (piece B).card
            = ∑ _B ∈ Bq, 3 := Finset.sum_congr rfl hpiece_card
          _ = Bq.card * 3 := by simp
          _ = 15 := by rw [hBq5]
      omega
  -- Now evaluate `120 = ∑_{x, y ∈ V₄ \ {0}} (ω₄ x y).val` over the partition `Bq.biUnion piece`!
  let cross : Submodule (ZMod 2) H → Submodule (ZMod 2) H → ℕ :=
    fun B₁ B₂ =>
      if B₁ ∈ Bq ∧ B₂ ∈ Bq then
        ∑ x ∈ piece B₁, ∑ y ∈ piece B₂, (ω₄.toFun x y).val
      else 0
  have h120 : ∑ B₁ ∈ Bq, ∑ B₂ ∈ Bq, cross B₁ B₂ = 120 := by
    calc ∑ B₁ ∈ Bq, ∑ B₂ ∈ Bq, cross B₁ B₂
        = ∑ B₁ ∈ Bq, ∑ B₂ ∈ Bq, ∑ x ∈ piece B₁, ∑ y ∈ piece B₂, (ω₄.toFun x y).val :=
            Finset.sum_congr rfl (fun B₁ hB₁ =>
              Finset.sum_congr rfl (fun B₂ hB₂ => by simp [cross, hB₁, hB₂]))
      _ = ∑ B₁ ∈ Bq, ∑ x ∈ piece B₁, ∑ B₂ ∈ Bq, ∑ y ∈ piece B₂, (ω₄.toFun x y).val :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ x ∈ Bq.biUnion piece, ∑ y ∈ Bq.biUnion piece, (ω₄.toFun x y).val := by
            rw [Finset.sum_biUnion hdisj]
            refine Finset.sum_congr rfl (fun _ _ =>
              Finset.sum_congr rfl (fun _ _ => (Finset.sum_biUnion hdisj).symm))
      _ = 120 := by
            rw [hU_eq]
            exact altForm_sum_four_space_val ω₄ hV₄_dim hω₄_rad
  have hsplit_diag :
      ∑ B₁ ∈ Bq, ∑ B₂ ∈ Bq, cross B₁ B₂ =
        (∑ B ∈ Bq, cross B B) + ∑ B₁ ∈ Bq, ∑ B₂ ∈ Bq.erase B₁, cross B₁ B₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun B₁ hB₁ => ?_)
    exact (Finset.add_sum_erase Bq (fun B₂ => cross B₁ B₂) hB₁).symm
  have hcross_sym : ∀ B₁ B₂, cross B₁ B₂ = cross B₂ B₁ := by
    intro B₁ B₂
    dsimp [cross]
    by_cases h12 : B₁ ∈ Bq ∧ B₂ ∈ Bq
    · simp only [h12.1, h12.2, and_self, ↓reduceIte]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
      rw [ω₄.symm]
    · have h21 : ¬ (B₂ ∈ Bq ∧ B₁ ∈ Bq) := fun h => h12 ⟨h.2, h.1⟩
      simp [h12, h21]
  have hcross_even : ∀ B₁ B₂, 2 ∣ cross B₁ B₂ := by
    intro B₁ B₂
    dsimp [cross]
    by_cases h12 : B₁ ∈ Bq ∧ B₂ ∈ Bq
    · simp only [h12, and_self, ↓reduceIte]
      refine Finset.dvd_sum (fun x _ => ?_)
      rcases altForm_sum_two_subspace_val ω₄ (hM_dim2 B₂ h12.2) x with ⟨_, h0⟩ | ⟨_, h2⟩
      · rw [h0]; exact dvd_zero 2
      · rw [h2]
    · simp [h12]
  have h4_off : 4 ∣ ∑ B₁ ∈ Bq, ∑ B₂ ∈ Bq.erase B₁, cross B₁ B₂ :=
    four_dvd_sum_erase_symm_even Bq cross hcross_sym hcross_even
  -- Evaluate the diagonal `cross B B`: `0` if `IsTotallyIsotropic ω B`, `6` otherwise!
  let nTI_q := 𝒦.blocks.filter (fun B => q ∈ B ∧ ¬ IsTotallyIsotropic ω B)
  have hM_TI_iff : ∀ B ∈ Bq, IsTotallyIsotropic ω₄ (M_of B) ↔ IsTotallyIsotropic ω B := by
    intro B hB
    obtain ⟨hBk, hqB⟩ := Finset.mem_filter.mp hB
    have hBG : B ≤ G := block_le_betaFlat_of_mem_focus 𝒦 hβ hBk hqB
    constructor
    · intro hM x hxB y hyB
      have hxM : Submodule.Quotient.mk (⟨x, hBG hxB⟩ : G) ∈ M_of B :=
        Submodule.mem_map_of_mem (show (⟨x, hBG hxB⟩ : G) ∈ B.comap G.subtype from hxB)
      have hyM : Submodule.Quotient.mk (⟨y, hBG hyB⟩ : G) ∈ M_of B :=
        Submodule.mem_map_of_mem (show (⟨y, hBG hyB⟩ : G) ∈ B.comap G.subtype from hyB)
      exact hM _ hxM _ hyM
    · intro hB_TI z₁ hz₁ z₂ hz₂
      obtain ⟨u₁, hu₁B, rfl⟩ := Submodule.mem_map.mp hz₁
      obtain ⟨u₂, hu₂B, rfl⟩ := Submodule.mem_map.mp hz₂
      exact hB_TI u₁.1 hu₁B u₂.1 hu₂B
  have hdiag_val : ∀ B ∈ Bq, cross B B = if ¬ IsTotallyIsotropic ω B then 6 else 0 := by
    intro B hB
    dsimp [cross]
    simp only [hB, and_self, ↓reduceIte]
    by_cases hnTI : ¬ IsTotallyIsotropic ω B
    · simp only [hnTI]
      have hnM : ¬ IsTotallyIsotropic ω₄ (M_of B) := fun h => hnTI ((hM_TI_iff B hB).mp h)
      let ωM := ω₄.restrict (M_of B)
      have hev := even_finrank_sub_radical ωM
      rw [hM_dim2 B hB] at hev
      have hle2 : Module.finrank (ZMod 2) ωM.radical ≤ 2 :=
        (Submodule.finrank_le ωM.radical).trans (hM_dim2 B hB).le
      have hne2 : Module.finrank (ZMod 2) ωM.radical ≠ 2 := by
        intro h2
        have htop : ωM.radical = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h2, hM_dim2 B hB])
        apply hnM
        intro x hx y hy
        have hmem : (⟨x, hx⟩ : M_of B) ∈ ωM.radical := by rw [htop]; trivial
        exact (ωM.mem_radical_iff.mp hmem) ⟨y, hy⟩
      have hrad0 : ωM.radical = ⊥ := by
        obtain ⟨m, hm⟩ := hev
        exact Submodule.finrank_eq_zero.mp (by omega)
      calc ∑ x ∈ piece B, ∑ y ∈ piece B, (ω₄.toFun x y).val
          = ∑ _x ∈ piece B, 2 := Finset.sum_congr rfl (fun x hx => by
              obtain ⟨hx_er, hxM⟩ := Finset.mem_filter.mp hx
              have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx_er).1
              have hnot_le : ¬ M_of B ≤ ω₄.orth x := by
                intro hle
                have hrad_mem : (⟨x, hxM⟩ : M_of B) ∈ ωM.radical := by
                  rw [ω₄.mem_restrict_radical_iff, AltForm.mem_subspaceOrth]
                  intro y hyM
                  rw [ω₄.symm]
                  exact hle hyM
                rw [hrad0, Submodule.mem_bot] at hrad_mem
                exact hx0 (congrArg Subtype.val hrad_mem)
              rcases altForm_sum_two_subspace_val ω₄ (hM_dim2 B hB) x with ⟨hle, _⟩ | ⟨_, h2⟩
              · exact absurd hle hnot_le
              · exact h2)
        _ = (piece B).card * 2 := by simp
        _ = 6 := by rw [hpiece_card B hB]
    · simp only [hnTI]
      push Not at hnTI
      have hM_TI : IsTotallyIsotropic ω₄ (M_of B) := (hM_TI_iff B hB).mpr hnTI
      refine Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (fun y hy => ?_))
      have h0 := hM_TI x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2
      simp [h0]
  have hdiag_sum : ∑ B ∈ Bq, cross B B = 6 * nTI_q.card := by
    have hnTI_eq : nTI_q = Bq.filter (fun B => ¬ IsTotallyIsotropic ω B) := by
      ext B; simp [nTI_q, Bq, and_assoc]
    rw [hnTI_eq]
    calc ∑ B ∈ Bq, cross B B
        = ∑ B ∈ Bq, if ¬ IsTotallyIsotropic ω B then 6 else 0 :=
            Finset.sum_congr rfl hdiag_val
      _ = ∑ _B ∈ Bq.filter (fun B => ¬ IsTotallyIsotropic ω B), 6 := by
            rw [← Finset.sum_filter]
      _ = 6 * (Bq.filter (fun B => ¬ IsTotallyIsotropic ω B)).card := by
            simp [mul_comm]
  rw [hsplit_diag, hdiag_sum] at h120
  obtain ⟨k, hk⟩ := h4_off
  rw [even_iff_two_dvd]
  have hdiv : 2 ∣ nTI_q.card := ⟨(120 - 4 * k) / 12, by omega⟩
  exact hdiv

/-! ### Soundness of `checkAllSpreadsOf` and Kurz Lemma 5.6 -/

private def lineMask3 (t : Nat × Nat × Nat) : Nat :=
  (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)

private lemma nat_or_and_eq_zero {x y z : Nat} (hx : x &&& z = 0) (hy : y &&& z = 0) :
    (x ||| y) &&& z = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h1 : (x &&& z).testBit k = false := by rw [hx]; exact Nat.zero_testBit k
  have h2 : (y &&& z).testBit k = false := by rw [hy]; exact Nat.zero_testBit k
  rw [Nat.testBit_and] at h1 h2
  rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  rcases Bool.dichotomy (x.testBit k) with hx' | hx' <;>
    rcases Bool.dichotomy (y.testBit k) with hy' | hy' <;>
    rcases Bool.dichotomy (z.testBit k) with hz' | hz' <;>
    simp_all

private lemma nat_and_eq_zero_of_or_and_eq_zero {x y z : Nat} (h : (x ||| y) &&& z = 0) :
    x &&& z = 0 ∧ y &&& z = 0 := by
  constructor <;>
  · apply Nat.eq_of_testBit_eq
    intro k
    have hk : ((x ||| y) &&& z).testBit k = false := by rw [h]; exact Nat.zero_testBit k
    rw [Nat.testBit_and, Nat.testBit_or] at hk
    rw [Nat.testBit_and, Nat.zero_testBit]
    rcases Bool.dichotomy (x.testBit k) with hx' | hx' <;>
      rcases Bool.dichotomy (y.testBit k) with hy' | hy' <;>
      rcases Bool.dichotomy (z.testBit k) with hz' | hz' <;>
      simp_all

private lemma one_shiftLeft_testBit_self (p : Nat) : (1 <<< p).testBit p = true := by
  rw [Nat.shiftLeft_eq, one_mul]
  induction p with
  | zero => rfl
  | succ k ih =>
      rw [Nat.pow_succ, Nat.testBit_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      exact ih

private lemma lineMask3_and_shift_ne_zero (t : Nat × Nat × Nat) (p : Nat)
    (hp : p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) :
    (lineMask3 t &&& (1 <<< p)) ≠ 0 := by
  intro h0
  have htb : (lineMask3 t &&& (1 <<< p)).testBit p = false := by
    rw [h0]; exact Nat.zero_testBit p
  rw [Nat.testBit_and, one_shiftLeft_testBit_self, Bool.and_true] at htb
  dsimp [lineMask3] at htb
  rw [Nat.testBit_or, Nat.testBit_or] at htb
  rcases hp with rfl | rfl | rfl
  · rw [one_shiftLeft_testBit_self] at htb; simp at htb
  · rw [one_shiftLeft_testBit_self] at htb; simp at htb
  · rw [one_shiftLeft_testBit_self] at htb; simp at htb

/-- Soundness of `checkAllSpreadsOf`: if `checkAllSpreadsOf lines pred fuel mask chosen = true` and
`rem` is a pairwise bit-disjoint subset of `lines` (`rem.card < fuel`) disjoint from `mask` that
covers every uncovered point `1..15`, then `pred` holds on some `sp` whose elements come from
`chosen ∪ rem`. -/
lemma checkAllSpreadsOf_sound (lines : List (Nat × Nat × Nat))
    (pred : List (Nat × Nat × Nat) → Bool) :
    ∀ (fuel mask : Nat) (chosen : List (Nat × Nat × Nat))
      (rem : Finset (Nat × Nat × Nat)),
      rem.card < fuel →
      (∀ t ∈ rem, t ∈ lines) →
      (∀ t ∈ rem, (mask &&& lineMask3 t) = 0) →
      (∀ t₁ ∈ rem, ∀ t₂ ∈ rem, t₁ ≠ t₂ → (lineMask3 t₁ &&& lineMask3 t₂) = 0) →
      (∀ i ∈ List.range 15, (mask &&& (1 <<< (i + 1))) = 0 →
        ∃ t ∈ rem, i + 1 = t.1 ∨ i + 1 = t.2.1 ∨ i + 1 = t.2.2) →
      checkAllSpreadsOf lines pred fuel mask chosen = true →
      ∃ sp : List (Nat × Nat × Nat),
        (∀ t ∈ sp, t ∈ chosen ∨ t ∈ rem) ∧ pred sp = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ _ rem hlt
      exact absurd hlt (Nat.not_lt_zero _)
  | succ fuel ih =>
      intro mask chosen rem hlt hsub hmask hdisj hcov hchk
      unfold checkAllSpreadsOf at hchk
      by_cases hm : (mask == 0xFFFE) = true
      · simp only [hm, ↓reduceIte] at hchk
        exact ⟨chosen, fun t ht => Or.inl ht, hchk⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hfind : (List.range 15).find? (fun i => (mask &&& (1 <<< (i + 1))) == 0) with
        | none =>
            simp only [hfind] at hchk
            exact ⟨chosen, fun t ht => Or.inl ht, hchk⟩
        | some i =>
            simp only [hfind] at hchk
            obtain ⟨hi_pred, as, bs, hrange_eq, _⟩ := List.find?_eq_some_iff_append.mp hfind
            have hi_mem : i ∈ List.range 15 := by
              rw [hrange_eq]
              exact List.mem_append_right as List.mem_cons_self
            rw [beq_iff_eq] at hi_pred
            obtain ⟨t, ht_rem, ht_hit⟩ := hcov i hi_mem hi_pred
            have ht_cand : t ∈ lines.filter (fun (a, b, c) =>
                (i + 1 == a || i + 1 == b || i + 1 == c) &&
                (mask &&& ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c))) == 0) := by
              rw [List.mem_filter]
              refine ⟨hsub t ht_rem, ?_⟩
              rcases t with ⟨a, b, c⟩
              dsimp at ht_hit ⊢
              rw [Bool.and_eq_true, beq_iff_eq]
              refine ⟨?_, hmask (a, b, c) ht_rem⟩
              rcases ht_hit with h1 | h2 | h3
              · simp [h1]
              · simp [h2]
              · simp [h3]
            have hchk' := List.all_eq_true.mp hchk t ht_cand
            rcases t with ⟨a, b, c⟩
            dsimp only at hchk'
            have hmask_assoc : (mask ||| (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)) =
                (mask ||| lineMask3 (a, b, c)) := by
              apply Nat.eq_of_testBit_eq
              intro k
              dsimp [lineMask3]
              simp [Nat.testBit_or, Bool.or_assoc]
            rw [hmask_assoc] at hchk'
            have hlt' : (rem.erase (a, b, c)).card < fuel := by
              have hc := Finset.card_erase_of_mem ht_rem
              have hpos : 0 < rem.card := Finset.card_pos.mpr ⟨(a, b, c), ht_rem⟩
              omega
            obtain ⟨sp, hsp_mem, hsp_pred⟩ :=
              ih (mask ||| lineMask3 (a, b, c)) ((a, b, c) :: chosen) (rem.erase (a, b, c))
                hlt'
                (fun t' ht' => hsub t' (Finset.mem_of_mem_erase ht'))
                (fun t' ht' => by
                  obtain ⟨ht'_ne, ht'_rem⟩ := Finset.mem_erase.mp ht'
                  exact nat_or_and_eq_zero (hmask t' ht'_rem)
                    (hdisj (a, b, c) ht_rem t' ht'_rem ht'_ne.symm))
                (fun t₁ ht₁ t₂ ht₂ hne =>
                  hdisj t₁ (Finset.mem_of_mem_erase ht₁) t₂ (Finset.mem_of_mem_erase ht₂) hne)
                (fun j hj hj0 => by
                  obtain ⟨hj_mask, hj_t⟩ := nat_and_eq_zero_of_or_and_eq_zero hj0
                  obtain ⟨t', ht'_rem, ht'_hit⟩ := hcov j hj hj_mask
                  have ht'_ne : t' ≠ (a, b, c) := by
                    rintro rfl
                    exact lineMask3_and_shift_ne_zero (a, b, c) (j + 1) ht'_hit hj_t
                  exact ⟨t', Finset.mem_erase.mpr ⟨ht'_ne, ht'_rem⟩, ht'_hit⟩)
                hchk'
            refine ⟨sp, ?_, hsp_pred⟩
            intro x hx
            rcases hsp_mem x hx with hch | her
            · rcases List.mem_cons.mp hch with rfl | hch'
              · exact Or.inr ht_rem
              · exact Or.inl hch'
            · exact Or.inr (Finset.mem_of_mem_erase her)

private lemma sortedTriple_mem_allTILinesW2_bool :
    ((List.range 16).all (fun a =>
      (List.range 16).all (fun b =>
        if a != 0 && b != 0 && a != b && sympBit4 a b == 0 then
          let c := a ^^^ b
          let t := sortedTriple a b c
          allTILinesW2.contains t &&
          (List.range 16).all (fun x =>
            (x == t.1 || x == t.2.1 || x == t.2.2) == (x == a || x == b || x == c))
        else true))) = true := by decide

private lemma sortedTriple_perm_three (a b c x : Nat) :
    (x = (sortedTriple a b c).1 ∨ x = (sortedTriple a b c).2.1 ∨ x = (sortedTriple a b c).2.2) ↔
      (x = a ∨ x = b ∨ x = c) := by
  dsimp [sortedTriple]
  split_ifs <;> tauto

private lemma sortedTriple_mem_allTILinesW2
    (a b : Fin 16) (ha0 : a.val ≠ 0) (hb0 : b.val ≠ 0) (hne : a ≠ b)
    (hsym : sympBit4 a.val b.val = 0) :
    let c := a.val ^^^ b.val
    let t := sortedTriple a.val b.val c
    t ∈ allTILinesW2 ∧
    (∀ x : Nat, (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) ↔
      (x = a.val ∨ x = b.val ∨ x = c)) := by
  have h1 := List.all_eq_true.mp sortedTriple_mem_allTILinesW2_bool a.val (List.mem_range.mpr a.isLt)
  have h2 := List.all_eq_true.mp h1 b.val (List.mem_range.mpr b.isLt)
  have hcond : (a.val != 0 && b.val != 0 && a.val != b.val && sympBit4 a.val b.val == 0) = true := by
    have hab : a.val ≠ b.val := fun h => hne (Fin.ext h)
    simp [ha0, hb0, hab, hsym]
  simp only [hcond, ↓reduceIte, Bool.and_eq_true] at h2
  exact ⟨List.contains_iff_mem.mp h2.1, sortedTriple_perm_three a.val b.val (a.val ^^^ b.val)⟩

private lemma vecToBit4_lt16 (x : Fin 4 → ZMod 2) : vecToBit4 x < 16 := by
  revert x
  decide

private lemma vecToBit4_inj (x y : Fin 4 → ZMod 2) (h : vecToBit4 x = vecToBit4 y) : x = y := by
  have hx := vecToBit4_roundtrip.1 x
  have hy := vecToBit4_roundtrip.1 y
  rw [h] at hx
  exact hx.symm.trans hy

/-- Convert a `2`-dimensional `sympBit4`-TI subspace of `Fin 4 → ZMod 2` into its sorted triple in
`allTILinesW2`. -/
private noncomputable def tiLineTripleOfSubspace
    (K : Submodule (ZMod 2) (Fin 4 → ZMod 2))
    (hK2 : Module.finrank (ZMod 2) K = 2) : Nat × Nat × Nat :=
  have hcard3 : ((Finset.univ.erase (0 : Fin 4 → ZMod 2)).filter (· ∈ K)).card = 3 := by
    rw [card_submodule_nonzero K, hK2]; rfl
  let S := (Finset.univ.erase (0 : Fin 4 → ZMod 2)).filter (· ∈ K)
  have hgt1 : 1 < S.card := by dsimp [S]; omega
  let u := Classical.choose (Finset.one_lt_card.mp hgt1)
  let hv_ex := Classical.choose_spec (Finset.one_lt_card.mp hgt1)
  let v := Classical.choose ( Classical.choose_spec (Finset.one_lt_card.mp hgt1) |>.2 )
  sortedTriple (vecToBit4 u) (vecToBit4 v) (vecToBit4 u ^^^ vecToBit4 v)

private lemma tiLineTripleOfSubspace_spec
    (K : Submodule (ZMod 2) (Fin 4 → ZMod 2))
    (hK2 : Module.finrank (ZMod 2) K = 2)
    (hTI : ∀ x ∈ K, ∀ y ∈ K, sympBit4 (vecToBit4 x) (vecToBit4 y) = 0) :
    let t := tiLineTripleOfSubspace K hK2
    t ∈ allTILinesW2 ∧
    (∀ b : Nat, (b = t.1 ∨ b = t.2.1 ∨ b = t.2.2) ↔
      ∃ z ∈ K, z ≠ 0 ∧ vecToBit4 z = b) := by
  dsimp [tiLineTripleOfSubspace]
  set S := (Finset.univ.erase (0 : Fin 4 → ZMod 2)).filter (· ∈ K)
  have hcard3 : S.card = 3 := by dsimp [S]; rw [card_submodule_nonzero K, hK2]; rfl
  have hgt1 : 1 < S.card := by omega
  set u := Classical.choose (Finset.one_lt_card.mp hgt1)
  have hu_spec := Classical.choose_spec (Finset.one_lt_card.mp hgt1)
  have huS : u ∈ S := hu_spec.1
  set v := Classical.choose hu_spec.2
  have hv_spec := Classical.choose_spec hu_spec.2
  have hvS : v ∈ S := hv_spec.1
  have huv_ne : u ≠ v := hv_spec.2
  have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp huS).1).1
  have hv0 : v ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hvS).1).1
  have huK : u ∈ K := (Finset.mem_filter.mp huS).2
  have hvK : v ∈ K := (Finset.mem_filter.mp hvS).2
  have hspan_eq : Submodule.span (ZMod 2) ({u, v} : Set (Fin 4 → ZMod 2)) = K := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · exact huK
      · exact hvK
    · rw [finrank_span_pair_eq_two hu0 hv0 huv_ne, hK2]
  have ha0 : vecToBit4 u ≠ 0 := fun h => hu0 (vecToBit4_inj u 0 (h.trans vecToBit4_roundtrip.2.2.2.symm))
  have hb0 : vecToBit4 v ≠ 0 := fun h => hv0 (vecToBit4_inj v 0 (h.trans vecToBit4_roundtrip.2.2.2.symm))
  have hab_ne : (⟨vecToBit4 u, vecToBit4_lt16 u⟩ : Fin 16) ≠ ⟨vecToBit4 v, vecToBit4_lt16 v⟩ :=
    fun h => huv_ne (vecToBit4_inj u v (congrArg Fin.val h))
  have hsym0 : sympBit4 (vecToBit4 u) (vecToBit4 v) = 0 := hTI u huK v hvK
  have hfin := sortedTriple_mem_allTILinesW2
    ⟨vecToBit4 u, vecToBit4_lt16 u⟩ ⟨vecToBit4 v, vecToBit4_lt16 v⟩ ha0 hb0 hab_ne hsym0
  dsimp only at hfin
  refine ⟨hfin.1, fun b => ?_⟩
  rw [hfin.2 b]
  have hadd_bit : vecToBit4 (u + v) = vecToBit4 u ^^^ vecToBit4 v := vecToBit4_roundtrip.2.2.1 u v
  have huv_add0 : u + v ≠ 0 := by
    intro h0
    have h2 : u = v := by
      have := congrArg (· + v) h0
      rw [add_assoc, zmod2_add_self, add_zero, zero_add] at this
      exact this
    exact huv_ne h2
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨u, huK, hu0, rfl⟩
    · exact ⟨v, hvK, hv0, rfl⟩
    · exact ⟨u + v, Submodule.add_mem K huK hvK, huv_add0, hadd_bit⟩
  · rintro ⟨z, hzK, hz0, rfl⟩
    rw [← hspan_eq, mem_span_pair_zmod2] at hzK
    rcases hzK with rfl | rfl | rfl | rfl
    · exact absurd rfl hz0
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hadd_bit)

/-- **Lemma 5.6**: Under a nondegenerate polarity `ω` carried by `𝒦`, any two focal points
`q₁, q₂ ∈ focalPoints 𝒦` whose `5` blocks are all totally isotropic satisfy `ω q₁ q₂ = 0`. -/
theorem orth_on_allTI_focalPoints {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H) (ω : AltForm H) (hrad : ω.radical = ⊥)
    (horth : ∀ q (hq : q ∈ focalPoints 𝒦), ω.orth q = betaFlatOfFocus 𝒦 hq)
    {q₁ q₂ : H}
    (hq₁ : q₁ ∈ focalPoints 𝒦)
    (hall₁ : ∀ B ∈ 𝒦.blocks, q₁ ∈ B → IsTotallyIsotropic ω B)
    (hq₂ : q₂ ∈ focalPoints 𝒦)
    (hall₂ : ∀ B ∈ 𝒦.blocks, q₂ ∈ B → IsTotallyIsotropic ω B) :
    ω.toFun q₁ q₂ = 0 := by
  by_contra hne0
  have h12 : ω.toFun q₁ q₂ = 1 := by
    rcases zmod2_smul_cases (ω.toFun q₁ q₂) with h0 | h1
    · exact absurd h0 hne0
    · exact h1
  have h21 : ω.toFun q₂ q₁ = 1 := by rw [ω.symm]; exact h12
  have hq₁0 : q₁ ≠ 0 := (betaFlatOfFocus_spec 𝒦 hq₁).2.1
  have hq₂0 : q₂ ≠ 0 := (betaFlatOfFocus_spec 𝒦 hq₂).2.1
  have hq_ne : q₁ ≠ q₂ := by
    rintro rfl
    rw [ω.alt q₁] at h12
    exact one_ne_zero h12.symm
  let P := Submodule.span (ZMod 2) ({q₁, q₂} : Set H)
  let S := ω.subspaceOrth P
  have hP2 : Module.finrank (ZMod 2) P = 2 := finrank_span_pair_eq_two hq₁0 hq₂0 hq_ne
  have hS4 : Module.finrank (ZMod 2) S = 4 := by
    have h1 := finrank_subspaceOrth_add_finrank ω hrad P
    rw [hP2, 𝒦.dim_eq_six] at h1
    dsimp [S]
    omega
  have hPS_inf : P ⊓ S = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z ⟨hzP, hzS⟩
    change z ∈ Submodule.span (ZMod 2) ({q₁, q₂} : Set H) at hzP
    rw [mem_span_pair_zmod2] at hzP
    rcases hzP with rfl | rfl | rfl | rfl
    · rfl
    · have h0 := hzS q₂ (Submodule.subset_span (by simp))
      rw [h21] at h0; exact absurd h0 one_ne_zero
    · have h0 := hzS q₁ (Submodule.subset_span (by simp))
      rw [h12] at h0; exact absurd h0 one_ne_zero
    · have h0 := hzS q₁ (Submodule.subset_span (by simp))
      rw [map_add, ω.alt q₁, h12, zero_add] at h0
      exact absurd h0 one_ne_zero
  have hPS_sup : P ⊔ S = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hg := Submodule.finrank_sup_add_finrank_inf_eq P S
    rw [hPS_inf, finrank_bot, add_zero, hP2, hS4] at hg
    rw [𝒦.dim_eq_six]
    omega
  have hSrad : (ω.restrict S).radical = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have huS_orth : (u : H) ∈ ω.subspaceOrth S := (ω.mem_restrict_radical_iff S u).mp hu
    have hu_rad : (u : H) ∈ ω.radical := by
      rw [ω.mem_radical_iff]
      intro w
      have hw : w ∈ P ⊔ S := by rw [hPS_sup]; trivial
      obtain ⟨p, hpP, s, hsS, rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add]
      have h1 : ω.toFun (u : H) p = 0 := by rw [ω.symm]; exact u.2 p hpP
      have h2 : ω.toFun (u : H) s = 0 := by rw [ω.symm]; exact huS_orth s hsS
      rw [h1, h2, add_zero]
    rw [hrad, Submodule.mem_bot] at hu_rad
    exact Subtype.ext hu_rad
  obtain ⟨φ, hφ⟩ := equiv_fin4_sympBit4 (ω.restrict S) hS4 hSrad
  -- Build a 5-line TI spread in `allTILinesW2` from any `q ∈ focalPoints 𝒦` whose blocks are all TI
  -- and which satisfies `S ≤ ω.orth q` and `q ∉ S`.
  have hbuild_spread : ∀ q (hq : q ∈ focalPoints 𝒦),
      (∀ B ∈ 𝒦.blocks, q ∈ B → IsTotallyIsotropic ω B) →
      S ≤ ω.orth q → q ∉ S →
      ∃ F : Finset (Nat × Nat × Nat),
        F.card = 5 ∧
        (∀ t ∈ F, t ∈ allTILinesW2) ∧
        (∀ t₁ ∈ F, ∀ t₂ ∈ F, t₁ ≠ t₂ → (lineMask3 t₁ &&& lineMask3 t₂) = 0) ∧
        (∀ i ∈ List.range 15, ∃ t ∈ F, i + 1 = t.1 ∨ i + 1 = t.2.1 ∨ i + 1 = t.2.2) ∧
        (∀ t ∈ F, ∃ B ∈ 𝒦.blocks, q ∈ B ∧
          ∀ b : Nat, (b = t.1 ∨ b = t.2.1 ∨ b = t.2.2) ↔
            ∃ s : S, (s : H) ∈ B ∧ (s : H) ≠ 0 ∧ vecToBit4 (φ s) = b) := by
    intro q hq hall hS_le hq_not_S
    let G := betaFlatOfFocus 𝒦 hq
    have hβ := betaFlatOfFocus_spec 𝒦 hq
    have hS_G : S ≤ G := by dsimp [G]; rw [← horth q hq]; exact hS_le
    let Bq := 𝒦.blocks.filter (fun B => q ∈ B)
    have hBq5 : Bq.card = 5 := 𝒦.five_blocks_through_point q hβ.2.1
    have hK_dim2 : ∀ B ∈ Bq,
        Module.finrank (ZMod 2) (((B ⊓ S).comap S.subtype).map (φ : S →ₗ[ZMod 2] (Fin 4 → ZMod 2))) = 2 := by
      intro B hB
      obtain ⟨hBk, hqB⟩ := Finset.mem_filter.mp hB
      have hBG : B ≤ G := block_le_betaFlat_of_mem_focus 𝒦 hβ hBk hqB
      have hBS_le : B ⊓ S ≤ S := inf_le_right
      have hnot_BS : ¬ B ≤ S := fun h => hq_not_S (h hqB)
      have hsup_lt : S < B ⊔ S := lt_of_le_of_ne le_sup_right (fun h => hnot_BS (le_sup_left.trans h.symm.le))
      have hsup_G : B ⊔ S ≤ G := sup_le hBG hS_G
      have hsup5 : Module.finrank (ZMod 2) (B ⊔ S : Submodule (ZMod 2) H) = 5 := by
        have hlt5 := Submodule.finrank_lt_finrank_of_lt hsup_lt
        have hle5 := Submodule.finrank_mono hsup_G
        rw [hS4] at hlt5
        rw [hβ.1] at hle5
        omega
      have hinf2 : Module.finrank (ZMod 2) (B ⊓ S : Submodule (ZMod 2) H) = 2 := by
        have hg := Submodule.finrank_sup_add_finrank_inf_eq B S
        rw [hsup5, 𝒦.block_finrank B hBk, hS4] at hg
        omega
      have hcomap2 : Module.finrank (ZMod 2) ((B ⊓ S).comap S.subtype) = 2 := by
        rw [LinearEquiv.finrank_eq (comapSubtypeLinearEquiv hBS_le), hinf2]
      rw [LinearEquiv.finrank_map_eq φ, hcomap2]
    have hK_TI : ∀ B ∈ Bq, ∀ x ∈ ((B ⊓ S).comap S.subtype).map (φ : S →ₗ[ZMod 2] (Fin 4 → ZMod 2)),
        ∀ y ∈ ((B ⊓ S).comap S.subtype).map (φ : S →ₗ[ZMod 2] (Fin 4 → ZMod 2)),
        sympBit4 (vecToBit4 x) (vecToBit4 y) = 0 := by
      intro B hB x hx y hy
      obtain ⟨hBk, hqB⟩ := Finset.mem_filter.mp hB
      obtain ⟨sx, hsx, rfl⟩ := Submodule.mem_map.mp hx
      obtain ⟨sy, hsy, rfl⟩ := Submodule.mem_map.mp hy
      change sympBit4 (vecToBit4 (φ sx)) (vecToBit4 (φ sy)) = 0
      rw [← hφ sx sy]
      have h0 : ω.toFun sx.1 sy.1 = 0 := hall B hBk hqB sx.1 hsx.1 sy.1 hsy.1
      change (ω.toFun sx.1 sy.1).val = 0
      rw [h0]; rfl
    let f : Submodule (ZMod 2) H → Nat × Nat × Nat :=
      fun B =>
        if hB : B ∈ Bq then
          tiLineTripleOfSubspace
            (((B ⊓ S).comap S.subtype).map (φ : S →ₗ[ZMod 2] (Fin 4 → ZMod 2)))
            (hK_dim2 B hB)
        else (0, 0, 0)
    have hf_spec : ∀ B (hB : B ∈ Bq),
        f B ∈ allTILinesW2 ∧
        (∀ b : Nat, (b = (f B).1 ∨ b = (f B).2.1 ∨ b = (f B).2.2) ↔
          ∃ s : S, (s : H) ∈ B ∧ (s : H) ≠ 0 ∧ vecToBit4 (φ s) = b) := by
      intro B hB
      have hsp := tiLineTripleOfSubspace_spec _ (hK_dim2 B hB) (hK_TI B hB)
      have hfeq : f B = tiLineTripleOfSubspace _ (hK_dim2 B hB) := by
        dsimp [f]; simp only [hB, ↓reduceDIte]
      rw [← hfeq] at hsp
      refine ⟨hsp.1, fun b => ?_⟩
      rw [hsp.2 b]
      constructor
      · rintro ⟨z, hz, hz0, rfl⟩
        obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp hz
        refine ⟨s, hs.1, ?_, rfl⟩
        intro hs0
        apply hz0
        have : s = 0 := Subtype.ext hs0
        rw [this, map_zero]
      · rintro ⟨s, hsB, hs0, rfl⟩
        refine ⟨φ s, Submodule.mem_map_of_mem (show s ∈ (B ⊓ S).comap S.subtype from ⟨hsB, s.2⟩), ?_, rfl⟩
        intro h0
        exact hs0 (congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff φ).mp h0))
    have hf_disj : ∀ B₁ ∈ Bq, ∀ B₂ ∈ Bq, B₁ ≠ B₂ →
        ∀ b : Nat, ¬ ((b = (f B₁).1 ∨ b = (f B₁).2.1 ∨ b = (f B₁).2.2) ∧
          (b = (f B₂).1 ∨ b = (f B₂).2.1 ∨ b = (f B₂).2.2)) := by
      intro B₁ hB₁ B₂ hB₂ hne b ⟨h1, h2⟩
      obtain ⟨s₁, hs₁B₁, hs₁0, rfl⟩ := (hf_spec B₁ hB₁).2 b |>.mp h1
      obtain ⟨s₂, hs₂B₂, _, hs₂_eq⟩ := (hf_spec B₂ hB₂).2 (vecToBit4 (φ s₁)) |>.mp h2
      have hs_eq : s₁ = s₂ := φ.injective (vecToBit4_inj (φ s₂) (φ s₁) hs₂_eq).symm
      subst hs_eq
      obtain ⟨hB₁k, hqB₁⟩ := Finset.mem_filter.mp hB₁
      obtain ⟨hB₂k, hqB₂⟩ := Finset.mem_filter.mp hB₂
      have hinf1 := 𝒦.line_at_most_one_block B₁ hB₁k B₂ hB₂k hne
      have heq_q := eq_of_finrank_le_one_of_ne_zero hinf1 ⟨hs₁B₁, hs₂B₂⟩ ⟨hqB₁, hqB₂⟩
        hs₁0 hβ.2.1
      exact hq_not_S (heq_q ▸ s₁.2)
    have hf_inj : Set.InjOn f Bq := by
      intro B₁ hB₁ B₂ hB₂ heq
      by_contra hne
      exact hf_disj B₁ hB₁ B₂ hB₂ hne (f B₁).1 ⟨Or.inl rfl, Or.inl (congrArg Prod.fst heq)⟩
    let F := Bq.image f
    refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hf_inj, hBq5]
    · intro t ht
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ht
      exact (hf_spec B hB).1
    · intro t₁ ht₁ t₂ ht₂ hne
      obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp ht₂
      have hBne : B₁ ≠ B₂ := fun h => hne (h ▸ rfl)
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.zero_testBit, Nat.testBit_and]
      by_cases hb1 : (lineMask3 (f B₁)).testBit b = true
      · have hb_in1 : b = (f B₁).1 ∨ b = (f B₁).2.1 ∨ b = (f B₁).2.2 := by
          dsimp [lineMask3] at hb1
          rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hb1
          have hsh : ∀ k : Nat, (1 <<< k).testBit b = true → b = k := by
            intro k hk
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hk
            exact of_decide_eq_true hk |>.symm
          rcases hb1 with (h | h) | h
          · exact Or.inl (hsh _ h)
          · exact Or.inr (Or.inl (hsh _ h))
          · exact Or.inr (Or.inr (hsh _ h))
        have hb2_false : (lineMask3 (f B₂)).testBit b = false := by
          by_contra hb2_not
          have hb2 : (lineMask3 (f B₂)).testBit b = true := Bool.eq_true_of_not_eq_false hb2_not
          dsimp [lineMask3] at hb2
          rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hb2
          have hsh : ∀ k : Nat, (1 <<< k).testBit b = true → b = k := by
            intro k hk
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hk
            exact of_decide_eq_true hk |>.symm
          have hb_in2 : b = (f B₂).1 ∨ b = (f B₂).2.1 ∨ b = (f B₂).2.2 := by
            rcases hb2 with (h | h) | h
            · exact Or.inl (hsh _ h)
            · exact Or.inr (Or.inl (hsh _ h))
            · exact Or.inr (Or.inr (hsh _ h))
          exact hf_disj B₁ hB₁ B₂ hB₂ hBne b ⟨hb_in1, hb_in2⟩
        rw [hb2_false, Bool.and_false]
      · have hb1_false : (lineMask3 (f B₁)).testBit b = false :=
          Bool.eq_false_iff.mpr hb1
        rw [hb1_false, Bool.false_and]
    · intro i hi
      have hi_lt : i < 15 := List.mem_range.mp hi
      let s : S := φ.symm (bit4ToVec (i + 1))
      have hs_bit : vecToBit4 (φ s) = i + 1 := by
        dsimp [s]
        rw [φ.apply_symm_apply]
        exact vecToBit4_roundtrip.2.1 ⟨i + 1, by omega⟩
      have hs0 : (s : H) ≠ 0 := by
        intro h0
        have : s = 0 := Subtype.ext h0
        rw [this, map_zero, vecToBit4_roundtrip.2.2.2] at hs_bit
        omega
      have hsG : (s : H) ∈ G := hS_G s.2
      have hsq : (s : H) ≠ q := fun h => hq_not_S (h ▸ s.2)
      obtain ⟨B, ⟨hBin, hsB⟩, _⟩ := betaFlat_exists_unique_innerBlock 𝒦 hβ hsG hs0 hsq
      obtain ⟨hBk, hBG⟩ := Finset.mem_filter.mp hBin
      have hqB : q ∈ B := hβ.2.2.2 B hBk hBG
      have hB_Bq : B ∈ Bq := Finset.mem_filter.mpr ⟨hBk, hqB⟩
      refine ⟨f B, Finset.mem_image_of_mem f hB_Bq, ?_⟩
      exact (hf_spec B hB_Bq).2 (i + 1) |>.mpr ⟨s, hsB, hs0, hs_bit⟩
    · intro t ht
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hBk, hqB⟩ := Finset.mem_filter.mp hB
      exact ⟨B, hBk, hqB, (hf_spec B hB).2⟩
  -- Apply `hbuild_spread` to `q₁` and `q₂`!
  have hS_q₁ : S ≤ ω.orth q₁ := fun s hs => hs q₁ (Submodule.subset_span (by simp))
  have hq₁_not_S : q₁ ∉ S := fun h => by
    have h0 := h q₂ (Submodule.subset_span (by simp))
    rw [h21] at h0; exact one_ne_zero h0
  have hS_q₂ : S ≤ ω.orth q₂ := fun s hs => hs q₂ (Submodule.subset_span (by simp))
  have hq₂_not_S : q₂ ∉ S := fun h => by
    have h0 := h q₁ (Submodule.subset_span (by simp))
    rw [h12] at h0; exact one_ne_zero h0
  obtain ⟨F₁, hF₁_card, hF₁_sub, hF₁_disj, hF₁_cov, hF₁_blk⟩ :=
    hbuild_spread q₁ hq₁ hall₁ hS_q₁ hq₁_not_S
  obtain ⟨F₂, hF₂_card, hF₂_sub, hF₂_disj, hF₂_cov, hF₂_blk⟩ :=
    hbuild_spread q₂ hq₂ hall₂ hS_q₂ hq₂_not_S
  obtain ⟨sp₁, hsp₁_mem, hsp₁_ok⟩ :=
    checkAllSpreadsOf_sound allTILinesW2
      (fun sp1 => checkAllSpreadsOf allTILinesW2 (fun sp2 => sp1.any (fun l => sp2.contains l)) 6 0 [])
      6 0 [] F₁ (by omega) hF₁_sub (fun _ _ => Nat.zero_and _) hF₁_disj
      (fun i hi _ => hF₁_cov i hi) w2NoTwoDisjointTISpreads
  obtain ⟨sp₂, hsp₂_mem, hsp₂_ok⟩ :=
    checkAllSpreadsOf_sound allTILinesW2
      (fun sp2 => sp₁.any (fun l => sp2.contains l))
      6 0 [] F₂ (by omega) hF₂_sub (fun _ _ => Nat.zero_and _) hF₂_disj
      (fun i hi _ => hF₂_cov i hi) hsp₁_ok
  rw [List.any_eq_true] at hsp₂_ok
  obtain ⟨t, ht_sp₁, ht_sp₂_c⟩ := hsp₂_ok
  have ht_sp₂ : t ∈ sp₂ := List.contains_iff_mem.mp ht_sp₂_c
  have ht_F₁ : t ∈ F₁ := by
    rcases hsp₁_mem t ht_sp₁ with hnil | h
    · simp at hnil
    · exact h
  have ht_F₂ : t ∈ F₂ := by
    rcases hsp₂_mem t ht_sp₂ with hnil | h
    · simp at hnil
    · exact h
  obtain ⟨B₁, hB₁k, hq₁B₁, ht_B₁⟩ := hF₁_blk t ht_F₁
  obtain ⟨B₂, hB₂k, hq₂B₂, ht_B₂⟩ := hF₂_blk t ht_F₂
  -- `B₁` and `B₂` share the `3` distinct nonzero vectors corresponding to `t.1, t.2.1, t.2.2`!
  have ht_w2 : t ∈ allTILinesW2 := hF₁_sub t ht_F₁
  have ht_ne_bool : (allTILinesW2.all (fun x => x.1 != x.2.1)) = true := by decide
  have ht_ne : t.1 ≠ t.2.1 := by
    have h := List.all_eq_true.mp ht_ne_bool t ht_w2
    simpa using h
  obtain ⟨s₁, hs₁B₁, hs₁0, hs₁_bit⟩ := (ht_B₁ t.1).mp (Or.inl rfl)
  obtain ⟨s₁', hs₁'B₂, _, hs₁'_bit⟩ := (ht_B₂ t.1).mp (Or.inl rfl)
  have hs₁_eq : s₁ = s₁' := φ.injective (vecToBit4_inj _ _ (hs₁_bit.trans hs₁'_bit.symm))
  have hs₁B₂ : (s₁ : H) ∈ B₂ := hs₁_eq ▸ hs₁'B₂
  obtain ⟨s₂, hs₂B₁, hs₂0, hs₂_bit⟩ := (ht_B₁ t.2.1).mp (Or.inr (Or.inl rfl))
  obtain ⟨s₂', hs₂'B₂, _, hs₂'_bit⟩ := (ht_B₂ t.2.1).mp (Or.inr (Or.inl rfl))
  have hs₂_eq : s₂ = s₂' := φ.injective (vecToBit4_inj _ _ (hs₂_bit.trans hs₂'_bit.symm))
  have hs₂B₂ : (s₂ : H) ∈ B₂ := hs₂_eq ▸ hs₂'B₂
  have hs12_ne : (s₁ : H) ≠ (s₂ : H) := by
    intro h
    have : s₁ = s₂ := Subtype.ext h
    rw [this, hs₂_bit] at hs₁_bit
    exact ht_ne hs₁_bit.symm
  have hBB_eq : B₁ = B₂ := by
    by_contra hBne
    have hinf1 := 𝒦.line_at_most_one_block B₁ hB₁k B₂ hB₂k hBne
    exact hs12_ne (eq_of_finrank_le_one_of_ne_zero hinf1 ⟨hs₁B₁, hs₁B₂⟩ ⟨hs₂B₁, hs₂B₂⟩ hs₁0 hs₂0)
  subst hBB_eq
  have h0 := hall₁ B₁ hB₁k hq₁B₁ q₁ hq₁B₁ q₂ hq₂B₂
  rw [h12] at h0
  exact one_ne_zero h0

/-! ### Enlarging to a `3`-Subspace and Kurz Theorem 5.7 (`|𝒳_H| ≥ 44` when `⟨𝒜'_H⟩ = H`) -/

/-- Any subspace `U ≤ W` with `finrank U ≤ k ≤ finrank W` can be enlarged to a `k`-subspace
`V ≤ W` containing `U`. -/
lemma exists_subspace_finrank_eq_of_le {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] (U : Submodule (ZMod 2) W) {k : ℕ}
    (hUk : Module.finrank (ZMod 2) U ≤ k) (hkW : k ≤ Module.finrank (ZMod 2) W) :
    ∃ V : Submodule (ZMod 2) W, U ≤ V ∧ Module.finrank (ZMod 2) V = k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hUk
  induction d generalizing U with
  | zero =>
      exact ⟨U, le_rfl, by omega⟩
  | succ d ih =>
      have hU_lt_W : Module.finrank (ZMod 2) U < Module.finrank (ZMod 2) W := by omega
      have hU_ne_top : U ≠ ⊤ := fun h => by rw [h, finrank_top] at hU_lt_W; omega
      have ⟨v, hvU⟩ : ∃ v : W, v ∉ U := by
        by_contra hall
        push Not at hall
        exact hU_ne_top (eq_top_iff.mpr (fun v _ => hall v))
      have hv0 : v ≠ 0 := fun h => hvU (h ▸ U.zero_mem)
      let P := Submodule.span (ZMod 2) ({v} : Set W)
      have hUP_inf : U ⊓ P = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro z ⟨hzU, hzP⟩
        change z ∈ Submodule.span (ZMod 2) ({v} : Set W) at hzP
        rw [mem_span_singleton_zmod2] at hzP
        rcases hzP with rfl | rfl
        · rfl
        · exact absurd hzU hvU
      have hU'_dim : Module.finrank (ZMod 2) (U ⊔ P : Submodule (ZMod 2) W) =
          Module.finrank (ZMod 2) U + 1 := by
        have hg := Submodule.finrank_sup_add_finrank_inf_eq U P
        rw [hUP_inf, finrank_bot, add_zero, finrank_span_singleton hv0] at hg
        exact hg
      obtain ⟨V, hUV, hVk⟩ := ih (U ⊔ P) (by omega) (by omega)
      exact ⟨V, le_sup_left.trans hUV, hVk⟩

private def vecToBit3 (x : Fin 3 → ZMod 2) : Nat :=
  (x 0).val + 2 * (x 1).val + 4 * (x 2).val

private def bit3ToVec (n : Nat) : Fin 3 → ZMod 2 :=
  fun i => (((n >>> i.val) &&& 1 : Nat) : ZMod 2)

private lemma vecToBit3_roundtrip :
    (∀ x : Fin 3 → ZMod 2, bit3ToVec (vecToBit3 x) = x) ∧
    (∀ k : Fin 8, vecToBit3 (bit3ToVec k.val) = k.val) ∧
    vecToBit3 0 = 0 := by decide

private lemma vecToBit3_lt8 (x : Fin 3 → ZMod 2) : vecToBit3 x < 8 := by
  revert x
  decide

private lemma pack7_bit :
    ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool) (k : Fin 7),
      let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
               (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
               (if b6 then 64 else 0)
      (((m >>> k.val) &&& 1) == 1) = [b0, b1, b2, b3, b4, b5, b6].get k := by decide

private lemma bitParity3_eq_dot :
    ∀ u x : Fin 3 → ZMod 2,
      ((((vecToBit3 u &&& vecToBit3 x) &&& 1) +
        (((vecToBit3 u &&& vecToBit3 x) >>> 1) &&& 1) +
        (((vecToBit3 u &&& vecToBit3 x) >>> 2) &&& 1)) % 2 == 0) =
      decide (∑ i : Fin 3, u i * x i = 0) := by decide

private lemma fano3_excess_bool :
    ((List.range 128).all (fun mask =>
      let pts := (List.range 7).filter (fun i => ((mask >>> i) &&& 1) == 1)
      if pts.length < 3 then true
      else
        let exc := (List.range 7).foldl (fun acc ui =>
          let u := ui + 1
          let cnt := (pts.filter (fun xi =>
            let v := u &&& (xi + 1)
            ((v &&& 1) + ((v >>> 1) &&& 1) + ((v >>> 2) &&& 1)) % 2 == 0)).length
          acc + (cnt - 1)) 0
        decide (exc ≤ 3 * pts.length - 6))) = true := by decide

private lemma fano3_excess_le_three_card_sub_six
    (S₀ : Finset (Fin 3 → ZMod 2))
    (hS₀ : S₀ ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 2)).powerset)
    (h3 : 3 ≤ S₀.card) :
    ∑ u ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 2)),
      ((S₀.filter (fun x => ∑ i : Fin 3, u i * x i = 0)).card - 1) ≤
      3 * S₀.card - 6 := by
  have hsub : S₀ ⊆ Finset.univ.erase 0 := Finset.mem_powerset.mp hS₀
  let b : Nat → Bool := fun j => decide (bit3ToVec (j + 1) ∈ S₀)
  let mask : Nat :=
    (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) +
    (if b 3 then 8 else 0) + (if b 4 then 16 else 0) + (if b 5 then 32 else 0) +
    (if b 6 then 64 else 0)
  have hmask_lt : mask < 128 := by
    dsimp [mask]
    split_ifs <;> omega
  have hbit_iff : ∀ i (hi : i < 7),
      (((mask >>> i) &&& 1) == 1) = decide (bit3ToVec (i + 1) ∈ S₀) := by
    intro i hi
    have hp := pack7_bit (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) ⟨i, hi⟩
    dsimp only at hp
    change (((mask >>> i) &&& 1) == 1) = [b 0, b 1, b 2, b 3, b 4, b 5, b 6].get ⟨i, hi⟩ at hp
    rw [hp]
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  have hfano := List.all_eq_true.mp fano3_excess_bool mask (List.mem_range.mpr hmask_lt)
  set pts := (List.range 7).filter (fun i => ((mask >>> i) &&& 1) == 1)
  have hpts_nodup : pts.Nodup := List.Nodup.filter _ List.nodup_range
  have hpts_toFinset_card : pts.toFinset.card = S₀.card := by
    apply Finset.card_bij (fun i _ => bit3ToVec (i + 1))
    · intro i hi
      obtain ⟨hi_r, hi_b⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
      rw [hbit_iff i (List.mem_range.mp hi_r), decide_eq_true_eq] at hi_b
      exact hi_b
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ < 7 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi₁)).1
      have h2 : i₂ < 7 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi₂)).1
      have hb1 := vecToBit3_roundtrip.2.1 ⟨i₁ + 1, by omega⟩
      have hb2 := vecToBit3_roundtrip.2.1 ⟨i₂ + 1, by omega⟩
      dsimp at hb1 hb2
      rw [heq, hb2] at hb1
      omega
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (hsub hx)).1
      have hbx_lt : vecToBit3 x < 8 := vecToBit3_lt8 x
      have hbx_pos : 1 ≤ vecToBit3 x := by
        by_contra h0
        have hbz : vecToBit3 x = 0 := by omega
        have hxr := vecToBit3_roundtrip.1 x
        rw [hbz] at hxr
        have h0r := vecToBit3_roundtrip.1 0
        rw [vecToBit3_roundtrip.2.2] at h0r
        exact hx0 (hxr.symm.trans h0r)
      refine ⟨vecToBit3 x - 1, ?_, by rw [Nat.sub_add_cancel hbx_pos, vecToBit3_roundtrip.1 x]⟩
      rw [List.mem_toFinset, List.mem_filter]
      have hlt7 : vecToBit3 x - 1 < 7 := by omega
      refine ⟨List.mem_range.mpr hlt7, ?_⟩
      rw [hbit_iff _ hlt7, Nat.sub_add_cancel hbx_pos, vecToBit3_roundtrip.1 x]
      exact decide_eq_true hx
  have hpts_len : pts.length = S₀.card := by
    rw [← List.toFinset_card_of_nodup hpts_nodup, hpts_toFinset_card]
  have hnot_lt3 : ¬ (pts.length < 3) := by omega
  simp only [pts, hnot_lt3, ↓reduceIte, decide_eq_true_eq] at hfano
  rw [← hpts_len]
  refine le_trans ?_ hfano
  have hfold_eq : ∀ (n : Nat) (f : Nat → Nat),
      (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ, ih]
  rw [hfold_eq 7]
  refine le_of_eq (Eq.symm (Finset.sum_bij (fun ui _ => bit3ToVec (ui + 1)) ?_ ?_ ?_ ?_))
  · intro ui hui
    have hlt7 : ui < 7 := Finset.mem_range.mp hui
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0
    have hb := vecToBit3_roundtrip.2.1 ⟨ui + 1, by omega⟩
    dsimp at hb
    rw [h0, vecToBit3_roundtrip.2.2] at hb
    omega
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 : u₁ < 7 := Finset.mem_range.mp hu₁
    have h2 : u₂ < 7 := Finset.mem_range.mp hu₂
    have hb1 := vecToBit3_roundtrip.2.1 ⟨u₁ + 1, by omega⟩
    have hb2 := vecToBit3_roundtrip.2.1 ⟨u₂ + 1, by omega⟩
    dsimp at hb1 hb2
    rw [heq, hb2] at hb1
    omega
  · intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have hbu_lt : vecToBit3 u < 8 := vecToBit3_lt8 u
    have hbu_pos : 1 ≤ vecToBit3 u := by
      by_contra h0
      have hbz : vecToBit3 u = 0 := by omega
      have hur := vecToBit3_roundtrip.1 u
      rw [hbz] at hur
      have h0r := vecToBit3_roundtrip.1 0
      rw [vecToBit3_roundtrip.2.2] at h0r
      exact hu0 (hur.symm.trans h0r)
    exact ⟨vecToBit3 u - 1, Finset.mem_range.mpr (by omega),
      by rw [Nat.sub_add_cancel hbu_pos, vecToBit3_roundtrip.1 u]⟩
  · intro ui hui
    have hui7 : ui < 7 := Finset.mem_range.mp hui
    congr 1
    set fpts := (List.filter (fun i => ((mask >>> i) &&& 1) == 1) (List.range 7)).filter
        (fun xi =>
          ((((ui + 1) &&& (xi + 1)) &&& 1) +
           ((((ui + 1) &&& (xi + 1)) >>> 1) &&& 1) +
           ((((ui + 1) &&& (xi + 1)) >>> 2) &&& 1)) % 2 == 0)
    have hfnodup : fpts.Nodup := List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range)
    rw [← List.toFinset_card_of_nodup hfnodup]
    apply Finset.card_bij (fun xi _ => bit3ToVec (xi + 1))
    · intro xi hxi
      obtain ⟨hxi_pts, hxi_par⟩ := List.mem_filter.mp (List.mem_toFinset.mp hxi)
      obtain ⟨hxi_r, hxi_b⟩ := List.mem_filter.mp hxi_pts
      have hxi7 : xi < 7 := List.mem_range.mp hxi_r
      rw [hbit_iff xi hxi7, decide_eq_true_eq] at hxi_b
      refine Finset.mem_filter.mpr ⟨hxi_b, ?_⟩
      have hbp := bitParity3_eq_dot (bit3ToVec (ui + 1)) (bit3ToVec (xi + 1))
      have hbu := vecToBit3_roundtrip.2.1 ⟨ui + 1, by omega⟩
      have hbx := vecToBit3_roundtrip.2.1 ⟨xi + 1, by omega⟩
      dsimp at hbu hbx
      rw [hbu, hbx] at hbp
      rw [hbp] at hxi_par
      exact of_decide_eq_true hxi_par
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁ < 7 := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp hx₁)).1).1
      have h2 : x₂ < 7 := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp hx₂)).1).1
      have hb1 := vecToBit3_roundtrip.2.1 ⟨x₁ + 1, by omega⟩
      have hb2 := vecToBit3_roundtrip.2.1 ⟨x₂ + 1, by omega⟩
      dsimp at hb1 hb2
      rw [heq, hb2] at hb1
      omega
    · intro x hx
      obtain ⟨hxS, hxdot⟩ := Finset.mem_filter.mp hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (hsub hxS)).1
      have hbx_lt : vecToBit3 x < 8 := vecToBit3_lt8 x
      have hbx_pos : 1 ≤ vecToBit3 x := by
        by_contra h0
        have hbz : vecToBit3 x = 0 := by omega
        have hxr := vecToBit3_roundtrip.1 x
        rw [hbz] at hxr
        have h0r := vecToBit3_roundtrip.1 0
        rw [vecToBit3_roundtrip.2.2] at h0r
        exact hx0 (hxr.symm.trans h0r)
      refine ⟨vecToBit3 x - 1, ?_, by rw [Nat.sub_add_cancel hbx_pos, vecToBit3_roundtrip.1 x]⟩
      rw [List.mem_toFinset, List.mem_filter]
      have hlt7 : vecToBit3 x - 1 < 7 := by omega
      refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hlt7, ?_⟩, ?_⟩
      · rw [hbit_iff _ hlt7, Nat.sub_add_cancel hbx_pos, vecToBit3_roundtrip.1 x]
        exact decide_eq_true hxS
      · have hbp := bitParity3_eq_dot (bit3ToVec (ui + 1)) x
        have hbu := vecToBit3_roundtrip.2.1 ⟨ui + 1, by omega⟩
        dsimp at hbu
        rw [hbu] at hbp
        rw [Nat.sub_add_cancel hbx_pos, hbp]
        exact decide_eq_true hxdot

/-- Every `2`-subspace of `Fin 3 → ZMod 2` is `{x | ∑ i, u i * x i = 0}` for a unique nonzero
dual vector `u : Fin 3 → ZMod 2`. -/
private lemma two_subspace_fin3_exists_unique_dual
    (M : Submodule (ZMod 2) (Fin 3 → ZMod 2))
    (hM2 : Module.finrank (ZMod 2) M = 2) :
    ∃ u : Fin 3 → ZMod 2, u ≠ 0 ∧
      (∀ x : Fin 3 → ZMod 2, x ∈ M ↔ ∑ i : Fin 3, u i * x i = 0) ∧
      (∀ u' : Fin 3 → ZMod 2, u' ≠ 0 →
        (∀ x : Fin 3 → ZMod 2, x ∈ M ↔ ∑ i : Fin 3, u' i * x i = 0) → u' = u) := by
  have hdim3 : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  let φ := linearFormOfHyperplane (F := M) (by rw [hM2, hdim3])
  have hker := linearFormOfHyperplane_ker (F := M) (by rw [hM2, hdim3])
  let u : Fin 3 → ZMod 2 := fun i => φ (Pi.single i 1)
  have hφ_eq : ∀ x : Fin 3 → ZMod 2, φ x = ∑ i : Fin 3, u i * x i := by
    intro x
    have hx_sum : x = ∑ i : Fin 3, x i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
  have hu0 : u ≠ 0 := by
    intro h0
    have hM_top : M = ⊤ := by
      rw [← hker, eq_top_iff]
      intro x _
      rw [LinearMap.mem_ker, hφ_eq x, h0]
      simp
    rw [hM_top, finrank_top, hdim3] at hM2
    omega
  have hM_iff : ∀ x : Fin 3 → ZMod 2, x ∈ M ↔ ∑ i : Fin 3, u i * x i = 0 := by
    intro x
    rw [← hker, LinearMap.mem_ker, hφ_eq]
  refine ⟨u, hu0, hM_iff, ?_⟩
  intro u' _ hM_u'
  ext j
  let ej : Fin 3 → ZMod 2 := Pi.single j 1
  have hsame := (hM_u' ej).symm.trans (hM_iff ej)
  have h1 : ∑ i : Fin 3, u' i * ej i = u' j := by
    rw [Finset.sum_eq_single j]
    · simp [ej]
    · intro i _ hij; simp [ej, Pi.single_eq_of_ne hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h2 : ∑ i : Fin 3, u i * ej i = u j := by
    rw [Finset.sum_eq_single j]
    · simp [ej]
    · intro i _ hij; simp [ej, Pi.single_eq_of_ne hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [h1, h2] at hsame
  exact (zmod2_eq_iff_zero_iff (u' j) (u j)).mpr hsame

/-- Helper for Theorem 5.7 (Case `W ∉ 𝒦.blocks`): if `𝒜zero` is a set of all-TI focal points of size
`≥ 3` contained in a `3`-subspace `W ∉ 𝒦.blocks`, then `2 * 𝒜zero.card + 6 ≤ TI_blocks.card`. -/
private lemma ti_blocks_ge_two_mul_add_six_of_not_mem_blocks {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H) (ω : AltForm H)
    (𝒜zero : Finset H)
    (h𝒜_sub : ∀ q ∈ 𝒜zero, q ∈ focalPoints 𝒦 ∧ ∀ B ∈ 𝒦.blocks, q ∈ B → IsTotallyIsotropic ω B)
    (h𝒜_ge3 : 3 ≤ 𝒜zero.card)
    (W : Submodule (ZMod 2) H) (hW3 : Module.finrank (ZMod 2) W = 3)
    (hW_not_blk : W ∉ 𝒦.blocks)
    (h𝒜_W : ∀ q ∈ 𝒜zero, q ∈ W) :
    2 * 𝒜zero.card + 6 ≤ (𝒦.blocks.filter (fun B => IsTotallyIsotropic ω B)).card := by
  let TI_blocks := 𝒦.blocks.filter (fun B => IsTotallyIsotropic ω B)
  obtain ⟨ψ⟩ : Nonempty (W ≃ₗ[ZMod 2] (Fin 3 → ZMod 2)) :=
    ⟨(Module.finBasisOfFinrankEq (ZMod 2) W hW3).equivFun⟩
  obtain ⟨toF3, htoF3_eq⟩ : ∃ f : H → (Fin 3 → ZMod 2),
      ∀ (q : H) (hq : q ∈ W), f q = ψ ⟨q, hq⟩ := by
    refine ⟨fun q => if hq : q ∈ W then ψ ⟨q, hq⟩ else 0, fun q hq => ?_⟩
    simp only [hq, ↓reduceDIte]
  let S₀ := 𝒜zero.image toF3
  have htoF3_inj : Set.InjOn toF3 𝒜zero := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe] at hq₁ hq₂
    have h1 := h𝒜_W q₁ hq₁
    have h2 := h𝒜_W q₂ hq₂
    rw [htoF3_eq q₁ h1, htoF3_eq q₂ h2] at heq
    exact congrArg Subtype.val (ψ.injective heq)
  have hS₀_card : S₀.card = 𝒜zero.card := Finset.card_image_of_injOn htoF3_inj
  have hS₀_pow : S₀ ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 2)).powerset := by
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hqW := h𝒜_W q hq
    have hq0 : q ≠ 0 := (betaFlatOfFocus_spec 𝒦 (h𝒜_sub q hq).1).2.1
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rw [htoF3_eq q hqW]
    intro h0
    exact hq0 (congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff ψ).mp h0))
  have hexc_fano := fano3_excess_le_three_card_sub_six S₀ hS₀_pow (by omega)
  rw [hS₀_card] at hexc_fano
  let c : Submodule (ZMod 2) H → ℕ := fun B => (𝒜zero.filter (· ∈ B)).card
  have hinc5 : ∑ B ∈ TI_blocks, c B = 5 * 𝒜zero.card := by
    calc ∑ B ∈ TI_blocks, c B
        = ∑ q ∈ 𝒜zero, (TI_blocks.filter (q ∈ ·)).card := by
            dsimp [c]
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
      _ = ∑ _q ∈ 𝒜zero, 5 := Finset.sum_congr rfl (fun q hq => by
            obtain ⟨hqf, hall_q⟩ := h𝒜_sub q hq
            have hq0 : q ≠ 0 := (betaFlatOfFocus_spec 𝒦 hqf).2.1
            have heq : TI_blocks.filter (q ∈ ·) = 𝒦.blocks.filter (q ∈ ·) := by
              ext B
              simp only [TI_blocks, Finset.mem_filter]
              exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hall_q B h.1 h.2⟩, h.2⟩⟩
            rw [heq, 𝒦.five_blocks_through_point q hq0])
      _ = 5 * 𝒜zero.card := by simp [mul_comm]
  let TI_pos := TI_blocks.filter (fun B => 1 ≤ c B)
  let TI_ge2 := TI_blocks.filter (fun B => 2 ≤ c B)
  have hpos_le : TI_pos.card ≤ TI_blocks.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hsum_split : ∑ B ∈ TI_blocks, c B = TI_pos.card + ∑ B ∈ TI_ge2, (c B - 1) := by
    have hs1 : ∑ B ∈ TI_blocks, c B = ∑ B ∈ TI_pos, c B := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro B hBTI hnot
      have h0 : ¬ 1 ≤ c B := fun h => hnot (Finset.mem_filter.mpr ⟨hBTI, h⟩)
      omega
    have hs2 : ∑ B ∈ TI_pos, (c B - 1) = ∑ B ∈ TI_ge2, (c B - 1) := by
      symm
      apply Finset.sum_subset (fun B hB => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hB
        exact Finset.mem_filter.mpr ⟨h1, by omega⟩)
      intro B hBp hnot
      obtain ⟨hBTI, h1⟩ := Finset.mem_filter.mp hBp
      have hlt2 : ¬ 2 ≤ c B := fun h => hnot (Finset.mem_filter.mpr ⟨hBTI, h⟩)
      omega
    rw [hs1, ← hs2]
    have hadd : TI_pos.card + ∑ B ∈ TI_pos, (c B - 1) = ∑ B ∈ TI_pos, (1 + (c B - 1)) := by
      rw [Finset.sum_add_distrib]
      simp
    rw [hadd]
    refine Finset.sum_congr rfl (fun B hB => ?_)
    have h1 : 1 ≤ c B := (Finset.mem_filter.mp hB).2
    omega
  have hM_dim2 : ∀ B ∈ TI_ge2,
      Module.finrank (ZMod 2) (((B ⊓ W).comap W.subtype).map (ψ : W →ₗ[ZMod 2] (Fin 3 → ZMod 2))) = 2 := by
    intro B hB
    obtain ⟨hBTI, hc2⟩ := Finset.mem_filter.mp hB
    have hBk : B ∈ 𝒦.blocks := (Finset.mem_filter.mp hBTI).1
    have hBW_ne : B ≠ W := fun h => hW_not_blk (h ▸ hBk)
    have hnot_W_le : ¬ W ≤ B := by
      intro hWB
      apply hBW_ne
      symm
      exact Submodule.eq_of_le_of_finrank_eq hWB (by rw [hW3, 𝒦.block_finrank B hBk])
    have hlt3 : B ⊓ W < W := lt_of_le_of_ne inf_le_right (fun h => hnot_W_le (h ▸ inf_le_left))
    have hle2 : Module.finrank (ZMod 2) (B ⊓ W : Submodule (ZMod 2) H) ≤ 2 := by
      have := Submodule.finrank_lt_finrank_of_lt hlt3
      omega
    have hc2' : 1 < (𝒜zero.filter (· ∈ B)).card := by dsimp [c] at hc2; omega
    obtain ⟨q₁, hq₁, q₂, hq₂, hq_ne⟩ := Finset.one_lt_card.mp hc2'
    obtain ⟨hq₁A, hq₁B⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂A, hq₂B⟩ := Finset.mem_filter.mp hq₂
    have hq₁0 : q₁ ≠ 0 := (betaFlatOfFocus_spec 𝒦 (h𝒜_sub q₁ hq₁A).1).2.1
    have hq₂0 : q₂ ≠ 0 := (betaFlatOfFocus_spec 𝒦 (h𝒜_sub q₂ hq₂A).1).2.1
    have hge2 : 2 ≤ Module.finrank (ZMod 2) (B ⊓ W : Submodule (ZMod 2) H) := by
      refine (finrank_span_pair_eq_two hq₁0 hq₂0 hq_ne).symm.le.trans (Submodule.finrank_mono ?_)
      rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · exact ⟨hq₁B, h𝒜_W z hq₁A⟩
      · exact ⟨hq₂B, h𝒜_W z hq₂A⟩
    have hinf2 : Module.finrank (ZMod 2) (B ⊓ W : Submodule (ZMod 2) H) = 2 := by omega
    rw [LinearEquiv.finrank_map_eq ψ,
      LinearEquiv.finrank_eq (comapSubtypeLinearEquiv (inf_le_right : B ⊓ W ≤ W)), hinf2]
  obtain ⟨dualOf, hdual_raw⟩ : ∃ d : Submodule (ZMod 2) H → (Fin 3 → ZMod 2),
      ∀ B (hB : B ∈ TI_ge2),
        d B ≠ 0 ∧
        (∀ x : Fin 3 → ZMod 2,
          x ∈ ((B ⊓ W).comap W.subtype).map (ψ : W →ₗ[ZMod 2] (Fin 3 → ZMod 2)) ↔
            ∑ i : Fin 3, d B i * x i = 0) := by
    refine ⟨fun B =>
      if hB : B ∈ TI_ge2 then
        Classical.choose (two_subspace_fin3_exists_unique_dual _ (hM_dim2 B hB))
      else 0, fun B hB => ?_⟩
    have hsp := Classical.choose_spec (two_subspace_fin3_exists_unique_dual _ (hM_dim2 B hB))
    simp only [hB, ↓reduceDIte]
    exact ⟨hsp.1, hsp.2.1⟩
  have hdual_spec : ∀ B (hB : B ∈ TI_ge2),
      dualOf B ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2) ∧
      c B = (S₀.filter (fun x => ∑ i : Fin 3, dualOf B i * x i = 0)).card := by
    intro B hB
    obtain ⟨hne0, hiff⟩ := hdual_raw B hB
    refine ⟨Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩, ?_⟩
    dsimp [c, S₀]
    apply Finset.card_bij (fun q _ => toF3 q)
    · intro q hq
      obtain ⟨hqA, hqB⟩ := Finset.mem_filter.mp hq
      have hqW := h𝒜_W q hqA
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem toF3 hqA, ?_⟩
      rw [← hiff (toF3 q), htoF3_eq q hqW]
      exact Submodule.mem_map_of_mem (show (⟨q, hqW⟩ : W) ∈ (B ⊓ W).comap W.subtype from ⟨hqB, hqW⟩)
    · intro q₁ hq₁ q₂ hq₂ heq
      exact htoF3_inj (Finset.mem_filter.mp hq₁).1 (Finset.mem_filter.mp hq₂).1 heq
    · intro x hx
      obtain ⟨hxS, hx0⟩ := Finset.mem_filter.mp hx
      obtain ⟨q, hqA, rfl⟩ := Finset.mem_image.mp hxS
      have hqW := h𝒜_W q hqA
      have hmemM := (hiff (toF3 q)).mpr hx0
      rw [htoF3_eq q hqW] at hmemM
      obtain ⟨w, hw, hw_eq⟩ := Submodule.mem_map.mp hmemM
      have hwq : w = ⟨q, hqW⟩ := ψ.injective hw_eq
      subst hwq
      exact ⟨q, Finset.mem_filter.mpr ⟨hqA, hw.1⟩, rfl⟩
  have hdual_inj : Set.InjOn dualOf TI_ge2 := by
    intro B₁ hB₁ B₂ hB₂ heq
    rw [Finset.mem_coe] at hB₁ hB₂
    by_contra hne
    have hiff₁ := (hdual_raw B₁ hB₁).2
    have hiff₂ := (hdual_raw B₂ hB₂).2
    rw [← heq] at hiff₂
    have hinf_eq : (B₁ ⊓ W : Submodule (ZMod 2) H) = B₂ ⊓ W := by
      ext z
      by_cases hzW : z ∈ W
      · constructor
        · intro ⟨hzB₁, _⟩
          have hm₁ : ψ ⟨z, hzW⟩ ∈ ((B₁ ⊓ W).comap W.subtype).map
              (ψ : W →ₗ[ZMod 2] (Fin 3 → ZMod 2)) :=
            Submodule.mem_map_of_mem (show (⟨z, hzW⟩ : W) ∈ (B₁ ⊓ W).comap W.subtype from ⟨hzB₁, hzW⟩)
          have hm₂ := (hiff₂ (ψ ⟨z, hzW⟩)).mpr ((hiff₁ (ψ ⟨z, hzW⟩)).mp hm₁)
          obtain ⟨w, hw, hw_eq⟩ := Submodule.mem_map.mp hm₂
          have hwz : w = ⟨z, hzW⟩ := ψ.injective hw_eq
          subst hwz
          exact hw
        · intro ⟨hzB₂, _⟩
          have hm₂ : ψ ⟨z, hzW⟩ ∈ ((B₂ ⊓ W).comap W.subtype).map
              (ψ : W →ₗ[ZMod 2] (Fin 3 → ZMod 2)) :=
            Submodule.mem_map_of_mem (show (⟨z, hzW⟩ : W) ∈ (B₂ ⊓ W).comap W.subtype from ⟨hzB₂, hzW⟩)
          have hm₁ := (hiff₁ (ψ ⟨z, hzW⟩)).mpr ((hiff₂ (ψ ⟨z, hzW⟩)).mp hm₂)
          obtain ⟨w, hw, hw_eq⟩ := Submodule.mem_map.mp hm₁
          have hwz : w = ⟨z, hzW⟩ := ψ.injective hw_eq
          subst hwz
          exact hw
      · simp [hzW]
    have hB₁k : B₁ ∈ 𝒦.blocks := (Finset.mem_filter.mp (Finset.mem_filter.mp hB₁).1).1
    have hB₂k : B₂ ∈ 𝒦.blocks := (Finset.mem_filter.mp (Finset.mem_filter.mp hB₂).1).1
    have hle1 := 𝒦.line_at_most_one_block B₁ hB₁k B₂ hB₂k hne
    have hge2 : 2 ≤ Module.finrank (ZMod 2) (B₁ ⊓ B₂ : Submodule (ZMod 2) H) := by
      have hsub : B₁ ⊓ W ≤ B₁ ⊓ B₂ :=
        le_inf inf_le_left (hinf_eq.le.trans inf_le_left)
      have h2 : Module.finrank (ZMod 2) (B₁ ⊓ W : Submodule (ZMod 2) H) = 2 := by
        have hm := hM_dim2 B₁ hB₁
        rwa [LinearEquiv.finrank_map_eq ψ,
          LinearEquiv.finrank_eq (comapSubtypeLinearEquiv (inf_le_right : B₁ ⊓ W ≤ W))] at hm
      exact h2.symm.le.trans (Submodule.finrank_mono hsub)
    omega
  let g : (Fin 3 → ZMod 2) → ℕ :=
    fun u => (S₀.filter (fun x => ∑ i : Fin 3, u i * x i = 0)).card - 1
  have hexc_le : ∑ B ∈ TI_ge2, (c B - 1) ≤ 3 * 𝒜zero.card - 6 := by
    calc ∑ B ∈ TI_ge2, (c B - 1)
        = ∑ B ∈ TI_ge2, g (dualOf B) :=
            Finset.sum_congr rfl (fun B hB => by dsimp [g]; rw [(hdual_spec B hB).2])
      _ = ∑ u ∈ TI_ge2.image dualOf, g u :=
            (Finset.sum_image (f := g) (fun B₁ hB₁ B₂ hB₂ h => hdual_inj hB₁ hB₂ h)).symm
      _ ≤ ∑ u ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), g u :=
            Finset.sum_le_sum_of_subset (fun u hu => by
              obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hu
              exact (hdual_spec B hB).1)
      _ ≤ 3 * 𝒜zero.card - 6 := hexc_fano
  dsimp [TI_blocks] at hpos_le ⊢
  omega

/-- **Theorem 5.7 (Kurz 2026)**: For every `HyperplaneSection H` whose focal points `focalPoints 𝒦`
span `H`, `44 ≤ (nonFocalPoints 𝒦).card`. -/
theorem card_nonFocalPoints_ge_forty_four_of_span_top {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H)
    (hspan : Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H) = ⊤) :
    44 ≤ (nonFocalPoints 𝒦).card := by
  by_contra hlt44
  push Not at hlt44
  have hle43 : (nonFocalPoints 𝒦).card ≤ 43 := by omega
  obtain ⟨ω, hrad, horth⟩ := exists_nondegenerate_polarity_of_span_top 𝒦 hspan (by omega)
  have hsum63 := card_nonFocalPoints_add_card_focalPoints 𝒦
  have hfoc20 : 20 ≤ (focalPoints 𝒦).card := by omega
  let TI_blocks := 𝒦.blocks.filter (fun B => IsTotallyIsotropic ω B)
  let nTI_blocks := 𝒦.blocks.filter (fun B => ¬ IsTotallyIsotropic ω B)
  have hblocks45 : TI_blocks.card + nTI_blocks.card = 45 := by
    rw [Finset.card_filter_add_card_filter_not]
    exact 𝒦.card_blocks
  have hnTI_le35 : nTI_blocks.card ≤ 35 := by
    have h6 : 6 * nTI_blocks.card ≤ ∑ B ∈ nTI_blocks, ((nonFocalPoints 𝒦).filter (· ∈ B)).card := by
      calc 6 * nTI_blocks.card
          = ∑ _B ∈ nTI_blocks, 6 := by simp [mul_comm]
        _ ≤ ∑ B ∈ nTI_blocks, ((nonFocalPoints 𝒦).filter (· ∈ B)).card :=
            Finset.sum_le_sum (fun B hB => by
              obtain ⟨hBk, hnTI⟩ := Finset.mem_filter.mp hB
              exact (nonTI_block_focal_le_one_and_nonFocal_ge_six 𝒦 ω horth hBk hnTI).2)
    have hswap : ∑ B ∈ nTI_blocks, ((nonFocalPoints 𝒦).filter (· ∈ B)).card =
        ∑ x ∈ nonFocalPoints 𝒦, (nTI_blocks.filter (x ∈ ·)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have h5 : ∑ x ∈ nonFocalPoints 𝒦, (nTI_blocks.filter (x ∈ ·)).card ≤
        5 * (nonFocalPoints 𝒦).card := by
      calc ∑ x ∈ nonFocalPoints 𝒦, (nTI_blocks.filter (x ∈ ·)).card
          ≤ ∑ x ∈ nonFocalPoints 𝒦, (𝒦.blocks.filter (x ∈ ·)).card :=
            Finset.sum_le_sum (fun x _ => Finset.card_le_card (fun B hB => by
              obtain ⟨hBn, hxB⟩ := Finset.mem_filter.mp hB
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hBn).1, hxB⟩))
        _ = ∑ _x ∈ nonFocalPoints 𝒦, 5 := Finset.sum_congr rfl (fun x hx => by
              have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
              exact 𝒦.five_blocks_through_point x hx0)
        _ = 5 * (nonFocalPoints 𝒦).card := by simp [mul_comm]
    omega
  let 𝒜zero := (focalPoints 𝒦).filter (fun q => ∀ B ∈ 𝒦.blocks, q ∈ B → IsTotallyIsotropic ω B)
  let 𝒜pos := (focalPoints 𝒦).filter (fun q => ¬ (∀ B ∈ 𝒦.blocks, q ∈ B → IsTotallyIsotropic ω B))
  have h𝒜_part : 𝒜zero.card + 𝒜pos.card = (focalPoints 𝒦).card :=
    Finset.card_filter_add_card_filter_not _
  have h2𝒜pos_le : 2 * 𝒜pos.card ≤ nTI_blocks.card := by
    have h2 : 2 * 𝒜pos.card ≤ ∑ q ∈ 𝒜pos, (nTI_blocks.filter (q ∈ ·)).card := by
      calc 2 * 𝒜pos.card
          = ∑ _q ∈ 𝒜pos, 2 := by simp [mul_comm]
        _ ≤ ∑ q ∈ 𝒜pos, (nTI_blocks.filter (q ∈ ·)).card :=
            Finset.sum_le_sum (fun q hq => by
              obtain ⟨hqf, hnot_all⟩ := Finset.mem_filter.mp hq
              push Not at hnot_all
              obtain ⟨B₀, hB₀k, hqB₀, hnTI₀⟩ := hnot_all
              have hev := even_nonTI_blocks_through_focalPoint 𝒦 ω hrad horth hqf
              have heq_set : nTI_blocks.filter (q ∈ ·) =
                  𝒦.blocks.filter (fun B => q ∈ B ∧ ¬ IsTotallyIsotropic ω B) := by
                ext B; simp [nTI_blocks, and_comm, and_left_comm]
              rw [heq_set]
              have hpos : 0 < (𝒦.blocks.filter (fun B => q ∈ B ∧ ¬ IsTotallyIsotropic ω B)).card :=
                Finset.card_pos.mpr ⟨B₀, Finset.mem_filter.mpr ⟨hB₀k, hqB₀, hnTI₀⟩⟩
              obtain ⟨m, hm⟩ := hev
              omega)
    have hswap : ∑ q ∈ 𝒜pos, (nTI_blocks.filter (q ∈ ·)).card =
        ∑ B ∈ nTI_blocks, (𝒜pos.filter (· ∈ B)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have h1 : ∑ B ∈ nTI_blocks, (𝒜pos.filter (· ∈ B)).card ≤ nTI_blocks.card := by
      calc ∑ B ∈ nTI_blocks, (𝒜pos.filter (· ∈ B)).card
          ≤ ∑ B ∈ nTI_blocks, ((focalPoints 𝒦).filter (· ∈ B)).card :=
            Finset.sum_le_sum (fun B _ => Finset.card_le_card
              (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
        _ ≤ ∑ _B ∈ nTI_blocks, 1 := Finset.sum_le_sum (fun B hB => by
              obtain ⟨hBk, hnTI⟩ := Finset.mem_filter.mp hB
              exact (nonTI_block_focal_le_one_and_nonFocal_ge_six 𝒦 ω horth hBk hnTI).1)
        _ = nTI_blocks.card := by simp
    omega
  have h𝒜zero_ge3 : 3 ≤ 𝒜zero.card := by omega
  let U₀ := Submodule.span (ZMod 2) (𝒜zero : Set H)
  have hU₀_le_orth : U₀ ≤ ω.subspaceOrth U₀ := by
    rw [Submodule.span_le]
    intro q₁ hq₁
    rw [SetLike.mem_coe, AltForm.mem_subspaceOrth]
    intro u hu
    refine Submodule.span_induction (p := fun u _ => ω.toFun u q₁ = 0)
      (fun q₂ hq₂ => by
        obtain ⟨hq₁f, hall₁⟩ := Finset.mem_filter.mp hq₁
        obtain ⟨hq₂f, hall₂⟩ := Finset.mem_filter.mp hq₂
        exact orth_on_allTI_focalPoints 𝒦 ω hrad horth hq₂f hall₂ hq₁f hall₁)
      (by simp)
      (fun x y _ _ hx hy => by simp [hx, hy])
      (fun c x _ hx => by simp [hx])
      hu
  have hU₀_le3 : Module.finrank (ZMod 2) U₀ ≤ 3 := by
    have h1 := finrank_subspaceOrth_add_finrank ω hrad U₀
    have h2 := Submodule.finrank_mono hU₀_le_orth
    rw [𝒦.dim_eq_six] at h1
    omega
  obtain ⟨W, hU₀W, hW3⟩ := exists_subspace_finrank_eq_of_le U₀ hU₀_le3 (by rw [𝒦.dim_eq_six]; decide)
  have h𝒜zero_W : ∀ q ∈ 𝒜zero, q ∈ W := fun q hq => hU₀W (Submodule.subset_span hq)
  have hTI_ge : 2 * 𝒜zero.card + 6 ≤ TI_blocks.card := by
    by_cases hW_blk : W ∈ 𝒦.blocks
    · obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < 𝒜zero.card)
      have hW_TI : W ∈ TI_blocks :=
        Finset.mem_filter.mpr ⟨hW_blk, (Finset.mem_filter.mp hq₀).2 W hW_blk (h𝒜zero_W q₀ hq₀)⟩
      let rest := TI_blocks.erase W
      have hrest_card : rest.card + 1 = TI_blocks.card := by
        have hc := Finset.card_erase_of_mem hW_TI
        have hpos : 0 < TI_blocks.card := Finset.card_pos.mpr ⟨W, hW_TI⟩
        dsimp [rest]
        omega
      let fib : H → Finset (Submodule (ZMod 2) H) := fun q => rest.filter (q ∈ ·)
      have hfib4 : ∀ q ∈ 𝒜zero, (fib q).card = 4 := by
        intro q hq
        obtain ⟨hqf, hall_q⟩ := Finset.mem_filter.mp hq
        have hq0 : q ≠ 0 := (betaFlatOfFocus_spec 𝒦 hqf).2.1
        have heq : fib q = (𝒦.blocks.filter (q ∈ ·)).erase W := by
          ext B
          simp only [fib, rest, TI_blocks, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hBW, hBk, _⟩, hqB⟩
            exact ⟨hBW, hBk, hqB⟩
          · rintro ⟨hBW, hBk, hqB⟩
            exact ⟨⟨hBW, hBk, hall_q B hBk hqB⟩, hqB⟩
        have hW_in : W ∈ 𝒦.blocks.filter (q ∈ ·) :=
          Finset.mem_filter.mpr ⟨hW_blk, h𝒜zero_W q hq⟩
        rw [heq, Finset.card_erase_of_mem hW_in, 𝒦.five_blocks_through_point q hq0]
      have hfib_disj : (𝒜zero : Set H).PairwiseDisjoint fib := by
        intro q₁ hq₁ q₂ hq₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro B hB₁ hB₂
        obtain ⟨hBr, hq₁B⟩ := Finset.mem_filter.mp hB₁
        have hq₂B : q₂ ∈ B := (Finset.mem_filter.mp hB₂).2
        obtain ⟨hBW, hBTI⟩ := Finset.mem_erase.mp hBr
        have hBk : B ∈ 𝒦.blocks := (Finset.mem_filter.mp hBTI).1
        have hq₁0 : q₁ ≠ 0 := (betaFlatOfFocus_spec 𝒦 (Finset.mem_filter.mp hq₁).1).2.1
        have hq₂0 : q₂ ≠ 0 := (betaFlatOfFocus_spec 𝒦 (Finset.mem_filter.mp hq₂).1).2.1
        have hinf1 := 𝒦.line_at_most_one_block B hBk W hW_blk hBW
        exact hne (eq_of_finrank_le_one_of_ne_zero hinf1
          ⟨hq₁B, h𝒜zero_W q₁ hq₁⟩ ⟨hq₂B, h𝒜zero_W q₂ hq₂⟩ hq₁0 hq₂0)
      have h4_le : 4 * 𝒜zero.card ≤ rest.card := by
        have hsub : 𝒜zero.biUnion fib ⊆ rest := by
          intro B hB
          obtain ⟨q, _, hBq⟩ := Finset.mem_biUnion.mp hB
          exact (Finset.mem_filter.mp hBq).1
        have hcard_u : (𝒜zero.biUnion fib).card = 4 * 𝒜zero.card := by
          rw [Finset.card_biUnion hfib_disj]
          calc ∑ q ∈ 𝒜zero, (fib q).card
              = ∑ _q ∈ 𝒜zero, 4 := Finset.sum_congr rfl hfib4
            _ = 4 * 𝒜zero.card := by simp [mul_comm]
        rw [← hcard_u]
        exact Finset.card_le_card hsub
      omega
    · exact ti_blocks_ge_two_mul_add_six_of_not_mem_blocks 𝒦 ω 𝒜zero
        (fun q hq => Finset.mem_filter.mp hq) h𝒜zero_ge3 W hW3 hW_blk h𝒜zero_W
  omega

/-- Dual `β`-flat corollary of Theorem 5.7: when `focalPoints 𝒦` spans `H`, `(betaFlats 𝒦).card ≤ 19`. -/
theorem card_betaFlats_le_nineteen_of_span_top {H : Type*} [AddCommGroup H]
    [Module (ZMod 2) H] [Fintype H] [DecidableEq H]
    (𝒦 : HyperplaneSection H)
    (hspan : Submodule.span (ZMod 2) (focalPoints 𝒦 : Set H) = ⊤) :
    (betaFlats 𝒦).card ≤ 19 := by
  have h44 := card_nonFocalPoints_ge_forty_four_of_span_top 𝒦 hspan
  have hsum := card_nonFocalPoints_add_card_betaFlats 𝒦
  omega

end TruthMines.BinaryQFanoAlphaBounds
