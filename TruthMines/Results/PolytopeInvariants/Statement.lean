module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Definitions and Claims for Centered Polytope Invariants (`arXiv:2611.36446v1`, Question 3.13)

Defines `CenteredPolytope`, `CenteredPolytope.mapLinearEquiv`, `freeSum`, `cartProd`, `freeJoin`,
`unitIntervalPoly`, `pentagonPoly`, and the closed claim `Claim.heQuestion3_13`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PolytopeInvariants

structure CenteredPolytope (d : ℕ) where
  verts : Finset (Fin d → ℝ)
  zero_not_mem : (0 : Fin d → ℝ) ∉ verts
  span_eq_top : Submodule.span ℝ (verts : Set (Fin d → ℝ)) = ⊤
  strict_pos_zero : ∃ w : (Fin d → ℝ) → ℝ,
    (∀ v ∈ verts, 0 < w v) ∧ (∑ v ∈ verts, w v = 1) ∧ (∑ v ∈ verts, w v • v = 0)
  exposed : ∀ v ∈ verts, ∃ φ : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ u ∈ verts, u ≠ v → φ u < φ v

/-- Every strictly exposing linear functional at a vertex of a centered polytope is strictly
positive at that vertex. -/
theorem CenteredPolytope.exposed_pos {d : ℕ} (P : CenteredPolytope d) {v : Fin d → ℝ}
    (hv : v ∈ P.verts) (φ : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ u ∈ P.verts, u ≠ v → φ u < φ v) : 0 < φ v := by
  obtain ⟨w, hw_pos, hw_sum, hw_zero⟩ := P.strict_pos_zero
  have hex_other : ∃ u ∈ P.verts, u ≠ v := by
    by_contra hall
    push Not at hall
    have hsub : P.verts = {v} := by
      ext u
      simp only [Finset.mem_singleton]
      exact ⟨hall u, fun h => h ▸ hv⟩
    rw [hsub, Finset.sum_singleton] at hw_zero
    have hv0 : v = 0 := (smul_eq_zero.mp hw_zero).resolve_left (ne_of_gt (hw_pos v hv))
    exact P.zero_not_mem (hv0 ▸ hv)
  obtain ⟨u₀, hu₀, hu₀ne⟩ := hex_other
  have hsum0 : ∑ u ∈ P.verts, w u * φ u = 0 := by
    calc ∑ u ∈ P.verts, w u * φ u
        = ∑ u ∈ P.verts, φ (w u • u) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [map_smul, smul_eq_mul]
      _ = φ (∑ u ∈ P.verts, w u • u) := (map_sum φ _ _).symm
      _ = 0 := by rw [hw_zero, map_zero]
  have hlt : ∑ u ∈ P.verts, w u * φ u < ∑ u ∈ P.verts, w u * φ v := by
    refine Finset.sum_lt_sum ?_ ⟨u₀, hu₀, mul_lt_mul_of_pos_left (hφ u₀ hu₀ hu₀ne) (hw_pos u₀ hu₀)⟩
    intro u hu
    by_cases huv : u = v
    · subst huv; exact le_rfl
    · exact le_of_lt (mul_lt_mul_of_pos_left (hφ u hu huv) (hw_pos u hu))
  rw [hsum0, ← Finset.sum_mul, hw_sum, one_mul] at hlt
  exact hlt

section BasicHelpers

/-- Linear embedding `ℝ^d →ₗ[ℝ] ℝ^(d + e)` into the first `d` coordinates. -/
def inlVec (d e : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + e) → ℝ) where
  toFun x := Fin.append x 0
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]
  map_smul' c x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]

/-- Linear embedding `ℝ^e →ₗ[ℝ] ℝ^(d + e)` into the last `e` coordinates. -/
def inrVec (d e : ℕ) : (Fin e → ℝ) →ₗ[ℝ] (Fin (d + e) → ℝ) where
  toFun y := Fin.append 0 y
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]
  map_smul' c x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]

/-- Projection `ℝ^(d + e) →ₗ[ℝ] ℝ^d` onto the first `d` coordinates. -/
def fstVec (d e : ℕ) : (Fin (d + e) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun z i := z (Fin.castAdd e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection `ℝ^(d + e) →ₗ[ℝ] ℝ^e` onto the last `e` coordinates. -/
def sndVec (d e : ℕ) : (Fin (d + e) → ℝ) →ₗ[ℝ] (Fin e → ℝ) where
  toFun z j := z (Fin.natAdd d j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem fstVec_inlVec (d e : ℕ) (x : Fin d → ℝ) : fstVec d e (inlVec d e x) = x := by
  funext i; simp [fstVec, inlVec, Fin.append_left]

@[simp] theorem sndVec_inlVec (d e : ℕ) (x : Fin d → ℝ) : sndVec d e (inlVec d e x) = 0 := by
  funext j; simp [sndVec, inlVec, Fin.append_right]

@[simp] theorem fstVec_inrVec (d e : ℕ) (y : Fin e → ℝ) : fstVec d e (inrVec d e y) = 0 := by
  funext i; simp [fstVec, inrVec, Fin.append_left]

@[simp] theorem sndVec_inrVec (d e : ℕ) (y : Fin e → ℝ) : sndVec d e (inrVec d e y) = y := by
  funext j; simp [sndVec, inrVec, Fin.append_right]

theorem inlVec_injective (d e : ℕ) : Function.Injective (inlVec d e) :=
  Function.LeftInverse.injective (fstVec_inlVec d e)

theorem inrVec_injective (d e : ℕ) : Function.Injective (inrVec d e) :=
  Function.LeftInverse.injective (sndVec_inrVec d e)

theorem inlVec_add_inrVec (d e : ℕ) (x : Fin d → ℝ) (y : Fin e → ℝ) :
    inlVec d e x + inrVec d e y = Fin.append x y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [inlVec, inrVec, Fin.append_left, Fin.append_right]

theorem vec_decomp (d e : ℕ) (z : Fin (d + e) → ℝ) :
    z = inlVec d e (fstVec d e z) + inrVec d e (sndVec d e z) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [inlVec, inrVec, fstVec, sndVec, Fin.append_left, Fin.append_right]

/-- Image of a centered polytope under a linear isomorphism. -/
noncomputable def CenteredPolytope.mapLinearEquiv {d d' : ℕ} (P : CenteredPolytope d)
    (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d' → ℝ)) : CenteredPolytope d' where
  verts := P.verts.image e
  zero_not_mem := by
    intro h
    obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp h
    have : v = 0 := e.injective (by simpa using hve)
    exact P.zero_not_mem (this ▸ hv)
  span_eq_top := by
    rw [Finset.coe_image]
    change Submodule.span ℝ (e.toLinearMap '' (P.verts : Set (Fin d → ℝ))) = ⊤
    rw [← Submodule.map_span, P.span_eq_top]
    ext y
    simp only [Submodule.mem_map, Submodule.mem_top, true_and, iff_true]
    exact ⟨e.symm y, e.apply_symm_apply y⟩
  strict_pos_zero := by
    obtain ⟨w, hw_pos, hw_sum, hw_zero⟩ := P.strict_pos_zero
    refine ⟨fun y => w (e.symm y), ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      simpa using hw_pos v hv
    · rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
      simpa using hw_sum
    · rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
      calc ∑ v ∈ P.verts, w (e.symm (e v)) • e v
          = ∑ v ∈ P.verts, e (w v • v) := by
              refine Finset.sum_congr rfl ?_
              intro v _
              simp [map_smul]
        _ = e (∑ v ∈ P.verts, w v • v) := (map_sum e _ _).symm
        _ = 0 := by rw [hw_zero, map_zero]
  exposed := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨φ, hφ⟩ := P.exposed v hv
    refine ⟨φ.comp e.symm.toLinearMap, fun z hz hne => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    have huv : u ≠ v := fun h => hne (by rw [h])
    simpa using hφ u hu huv

end BasicHelpers

section Operators

/-- **Free sum** `P ⊕ Q = conv(P × {0}, {0} × Q) ⊂ ℝ^(d + e)` (Section 2.2 of `arXiv:2611.36446v1`). -/
noncomputable def freeSum {d e : ℕ} (P : CenteredPolytope d) (Q : CenteredPolytope e) :
    CenteredPolytope (d + e) where
  verts := P.verts.image (inlVec d e) ∪ Q.verts.image (inrVec d e)
  zero_not_mem := by
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨fun v hv h => P.zero_not_mem ?_, fun v hv h => Q.zero_not_mem ?_⟩
    · have h0 : v = 0 := inlVec_injective d e (h.trans (map_zero _).symm)
      exact h0 ▸ hv
    · have h0 : v = 0 := inrVec_injective d e (h.trans (map_zero _).symm)
      exact h0 ▸ hv
  span_eq_top := by
    rw [eq_top_iff]
    intro z _
    rw [vec_decomp d e z]
    apply Submodule.add_mem
    · have hx : fstVec d e z ∈ Submodule.span ℝ (P.verts : Set (Fin d → ℝ)) := by
        rw [P.span_eq_top]; trivial
      have hmap : inlVec d e (fstVec d e z) ∈
          (Submodule.span ℝ (P.verts : Set (Fin d → ℝ))).map (inlVec d e) :=
        Submodule.mem_map_of_mem hx
      rw [Submodule.map_span] at hmap
      refine Submodule.span_mono ?_ hmap
      intro u hu
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union]
      exact Or.inl hu
    · have hy : sndVec d e z ∈ Submodule.span ℝ (Q.verts : Set (Fin e → ℝ)) := by
        rw [Q.span_eq_top]; trivial
      have hmap : inrVec d e (sndVec d e z) ∈
          (Submodule.span ℝ (Q.verts : Set (Fin e → ℝ))).map (inrVec d e) :=
        Submodule.mem_map_of_mem hy
      rw [Submodule.map_span] at hmap
      refine Submodule.span_mono ?_ hmap
      intro u hu
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union]
      exact Or.inr hu
  strict_pos_zero := by
    classical
    obtain ⟨wP, hwP_pos, hwP_sum, hwP_zero⟩ := P.strict_pos_zero
    obtain ⟨wQ, hwQ_pos, hwQ_sum, hwQ_zero⟩ := Q.strict_pos_zero
    have hdisj : Disjoint (P.verts.image (inlVec d e)) (Q.verts.image (inrVec d e)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hz2
      have : p = 0 := by
        have h := congrArg (fstVec d e) hqeq
        simpa using h.symm
      exact P.zero_not_mem (this ▸ hp)
    let w : (Fin (d + e) → ℝ) → ℝ := fun z =>
      if z ∈ P.verts.image (inlVec d e) then (1 / 2 : ℝ) * wP (fstVec d e z)
      else (1 / 2 : ℝ) * wQ (sndVec d e z)
    refine ⟨w, ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz1
        have hmem : inlVec d e p ∈ P.verts.image (inlVec d e) := Finset.mem_image_of_mem _ hp
        simp only [w, if_pos hmem, fstVec_inlVec]
        linarith [hwP_pos p hp]
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz2
        have hnot : inrVec d e q ∉ P.verts.image (inlVec d e) :=
          Finset.disjoint_right.mp hdisj (Finset.mem_image_of_mem _ hq)
        simp only [w, if_neg hnot, sndVec_inrVec]
        linarith [hwQ_pos q hq]
    · rw [Finset.sum_union hdisj]
      have h1 : ∑ z ∈ P.verts.image (inlVec d e), w z = 1 / 2 := by
        rw [Finset.sum_image (fun a _ b _ h => inlVec_injective d e h)]
        calc ∑ p ∈ P.verts, w (inlVec d e p)
            = ∑ p ∈ P.verts, (1 / 2 : ℝ) * wP p := by
                refine Finset.sum_congr rfl ?_
                intro p hp
                have hmem : inlVec d e p ∈ P.verts.image (inlVec d e) := Finset.mem_image_of_mem _ hp
                simp only [w, if_pos hmem, fstVec_inlVec]
          _ = (1 / 2 : ℝ) * ∑ p ∈ P.verts, wP p := (Finset.mul_sum _ _ _).symm
          _ = 1 / 2 := by rw [hwP_sum, mul_one]
      have h2 : ∑ z ∈ Q.verts.image (inrVec d e), w z = 1 / 2 := by
        rw [Finset.sum_image (fun a _ b _ h => inrVec_injective d e h)]
        calc ∑ q ∈ Q.verts, w (inrVec d e q)
            = ∑ q ∈ Q.verts, (1 / 2 : ℝ) * wQ q := by
                refine Finset.sum_congr rfl ?_
                intro q hq
                have hnot : inrVec d e q ∉ P.verts.image (inlVec d e) :=
                  Finset.disjoint_right.mp hdisj (Finset.mem_image_of_mem _ hq)
                simp only [w, if_neg hnot, sndVec_inrVec]
          _ = (1 / 2 : ℝ) * ∑ q ∈ Q.verts, wQ q := (Finset.mul_sum _ _ _).symm
          _ = 1 / 2 := by rw [hwQ_sum, mul_one]
      linarith
    · rw [Finset.sum_union hdisj]
      have h1 : ∑ z ∈ P.verts.image (inlVec d e), w z • z = 0 := by
        rw [Finset.sum_image (fun a _ b _ h => inlVec_injective d e h)]
        calc ∑ p ∈ P.verts, w (inlVec d e p) • inlVec d e p
            = ∑ p ∈ P.verts, (1 / 2 : ℝ) • inlVec d e (wP p • p) := by
                refine Finset.sum_congr rfl ?_
                intro p hp
                have hmem : inlVec d e p ∈ P.verts.image (inlVec d e) := Finset.mem_image_of_mem _ hp
                simp only [w, if_pos hmem, fstVec_inlVec, map_smul, smul_smul]
          _ = (1 / 2 : ℝ) • inlVec d e (∑ p ∈ P.verts, wP p • p) := by
                rw [← Finset.smul_sum, map_sum]
          _ = 0 := by rw [hwP_zero, map_zero, smul_zero]
      have h2 : ∑ z ∈ Q.verts.image (inrVec d e), w z • z = 0 := by
        rw [Finset.sum_image (fun a _ b _ h => inrVec_injective d e h)]
        calc ∑ q ∈ Q.verts, w (inrVec d e q) • inrVec d e q
            = ∑ q ∈ Q.verts, (1 / 2 : ℝ) • inrVec d e (wQ q • q) := by
                refine Finset.sum_congr rfl ?_
                intro q hq
                have hnot : inrVec d e q ∉ P.verts.image (inlVec d e) :=
                  Finset.disjoint_right.mp hdisj (Finset.mem_image_of_mem _ hq)
                simp only [w, if_neg hnot, sndVec_inrVec, map_smul, smul_smul]
          _ = (1 / 2 : ℝ) • inrVec d e (∑ q ∈ Q.verts, wQ q • q) := by
                rw [← Finset.smul_sum, map_sum]
          _ = 0 := by rw [hwQ_zero, map_zero, smul_zero]
      rw [h1, h2, add_zero]
  exposed := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨φ, hφ⟩ := P.exposed p hp
      have hpos : 0 < φ p := P.exposed_pos hp φ hφ
      refine ⟨φ.comp (fstVec d e), fun u hu hne => ?_⟩
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hu1
        have hpne : p' ≠ p := fun h => hne (by rw [h])
        simpa using hφ p' hp' hpne
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hu2
        simpa using hpos
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz2
      obtain ⟨φ, hφ⟩ := Q.exposed q hq
      have hpos : 0 < φ q := Q.exposed_pos hq φ hφ
      refine ⟨φ.comp (sndVec d e), fun u hu hne => ?_⟩
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu1
        simpa using hpos
      · obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hu2
        have hqne : q' ≠ q := fun h => hne (by rw [h])
        simpa using hφ q' hq' hqne

/-- **Cartesian product** `P × Q ⊂ ℝ^(d + e)` (Section 2.2 of `arXiv:2611.36446v1`). -/
noncomputable def cartProd {d e : ℕ} (P : CenteredPolytope d) (Q : CenteredPolytope e) :
    CenteredPolytope (d + e) where
  verts := (P.verts ×ˢ Q.verts).image (fun pq => Fin.append pq.1 pq.2)
  zero_not_mem := by
    simp only [Finset.mem_image, Finset.mem_product, not_exists, not_and]
    intro pq hpq hzero
    have hp : pq.1 = 0 := by
      have := congrArg (fstVec d e) hzero
      rw [← inlVec_add_inrVec] at this
      simpa using this
    exact P.zero_not_mem (hp ▸ hpq.1)
  span_eq_top := by
    obtain ⟨wP, _, hwP_sum, hwP_zero⟩ := P.strict_pos_zero
    obtain ⟨wQ, _, hwQ_sum, hwQ_zero⟩ := Q.strict_pos_zero
    have hmem_inl : ∀ p ∈ P.verts, inlVec d e p ∈
        Submodule.span ℝ (((P.verts ×ˢ Q.verts).image (fun pq => Fin.append pq.1 pq.2) :
          Finset (Fin (d + e) → ℝ)) : Set (Fin (d + e) → ℝ)) := by
      intro p hp
      have hcomb : ∑ q ∈ Q.verts, wQ q • Fin.append p q = inlVec d e p := by
        calc ∑ q ∈ Q.verts, wQ q • Fin.append p q
            = ∑ q ∈ Q.verts, (wQ q • inlVec d e p + inrVec d e (wQ q • q)) := by
                refine Finset.sum_congr rfl ?_
                intro q _
                rw [← inlVec_add_inrVec, smul_add, map_smul]
          _ = (∑ q ∈ Q.verts, wQ q) • inlVec d e p + inrVec d e (∑ q ∈ Q.verts, wQ q • q) := by
                rw [Finset.sum_add_distrib, ← Finset.sum_smul, map_sum]
          _ = inlVec d e p := by rw [hwQ_sum, one_smul, hwQ_zero, map_zero, add_zero]
      rw [← hcomb]
      refine Submodule.sum_mem _ ?_
      intro q hq
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)))
    have hmem_inr : ∀ q ∈ Q.verts, inrVec d e q ∈
        Submodule.span ℝ (((P.verts ×ˢ Q.verts).image (fun pq => Fin.append pq.1 pq.2) :
          Finset (Fin (d + e) → ℝ)) : Set (Fin (d + e) → ℝ)) := by
      intro q hq
      have hcomb : ∑ p ∈ P.verts, wP p • Fin.append p q = inrVec d e q := by
        calc ∑ p ∈ P.verts, wP p • Fin.append p q
            = ∑ p ∈ P.verts, (inlVec d e (wP p • p) + wP p • inrVec d e q) := by
                refine Finset.sum_congr rfl ?_
                intro p _
                rw [← inlVec_add_inrVec, smul_add, map_smul]
          _ = inlVec d e (∑ p ∈ P.verts, wP p • p) + (∑ p ∈ P.verts, wP p) • inrVec d e q := by
                rw [Finset.sum_add_distrib, map_sum, ← Finset.sum_smul]
          _ = inrVec d e q := by rw [hwP_zero, map_zero, zero_add, hwP_sum, one_smul]
      rw [← hcomb]
      refine Submodule.sum_mem _ ?_
      intro p hp
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)))
    rw [eq_top_iff]
    intro z _
    rw [vec_decomp d e z]
    apply Submodule.add_mem
    · have hx : fstVec d e z ∈ Submodule.span ℝ (P.verts : Set (Fin d → ℝ)) := by
        rw [P.span_eq_top]; trivial
      have hmap : inlVec d e (fstVec d e z) ∈
          (Submodule.span ℝ (P.verts : Set (Fin d → ℝ))).map (inlVec d e) :=
        Submodule.mem_map_of_mem hx
      rw [Submodule.map_span] at hmap
      refine (Submodule.span_le.mpr ?_) hmap
      rintro _ ⟨p, hp, rfl⟩
      exact hmem_inl p hp
    · have hy : sndVec d e z ∈ Submodule.span ℝ (Q.verts : Set (Fin e → ℝ)) := by
        rw [Q.span_eq_top]; trivial
      have hmap : inrVec d e (sndVec d e z) ∈
          (Submodule.span ℝ (Q.verts : Set (Fin e → ℝ))).map (inrVec d e) :=
        Submodule.mem_map_of_mem hy
      rw [Submodule.map_span] at hmap
      refine (Submodule.span_le.mpr ?_) hmap
      rintro _ ⟨q, hq, rfl⟩
      exact hmem_inr q hq
  strict_pos_zero := by
    obtain ⟨wP, hwP_pos, hwP_sum, hwP_zero⟩ := P.strict_pos_zero
    obtain ⟨wQ, hwQ_pos, hwQ_sum, hwQ_zero⟩ := Q.strict_pos_zero
    have hinj : Function.Injective (fun pq : (Fin d → ℝ) × (Fin e → ℝ) => Fin.append pq.1 pq.2) := by
      intro a b hab
      have h1 := congrArg (fstVec d e) hab
      have h2 := congrArg (sndVec d e) hab
      dsimp only at h1 h2
      rw [← inlVec_add_inrVec, ← inlVec_add_inrVec] at h1 h2
      simp only [map_add, fstVec_inlVec, fstVec_inrVec, sndVec_inlVec, sndVec_inrVec,
        add_zero, zero_add] at h1 h2
      exact Prod.ext h1 h2
    refine ⟨fun z => wP (fstVec d e z) * wQ (sndVec d e z), ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
      rw [← inlVec_add_inrVec]
      simp only [map_add, fstVec_inlVec, fstVec_inrVec, sndVec_inlVec, sndVec_inrVec,
        add_zero, zero_add]
      exact mul_pos (hwP_pos p hp) (hwQ_pos q hq)
    · rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_product]
      calc ∑ p ∈ P.verts, ∑ q ∈ Q.verts,
              wP (fstVec d e (Fin.append p q)) * wQ (sndVec d e (Fin.append p q))
          = ∑ p ∈ P.verts, ∑ q ∈ Q.verts, wP p * wQ q := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              rw [← inlVec_add_inrVec]; simp
        _ = (∑ p ∈ P.verts, wP p) * (∑ q ∈ Q.verts, wQ q) := (Finset.sum_mul_sum _ _ _ _).symm
        _ = 1 := by rw [hwP_sum, hwQ_sum, mul_one]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_product]
      calc ∑ p ∈ P.verts, ∑ q ∈ Q.verts,
              (wP (fstVec d e (Fin.append p q)) * wQ (sndVec d e (Fin.append p q))) • Fin.append p q
          = ∑ p ∈ P.verts, ∑ q ∈ Q.verts,
              (wQ q • inlVec d e (wP p • p) + wP p • inrVec d e (wQ q • q)) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              rw [← inlVec_add_inrVec]
              simp only [map_add, fstVec_inlVec, fstVec_inrVec, sndVec_inlVec, sndVec_inrVec,
                add_zero, zero_add, smul_add, map_smul, smul_smul]
              congr 1
              · rw [mul_comm]
        _ = (∑ q ∈ Q.verts, wQ q) • inlVec d e (∑ p ∈ P.verts, wP p • p) +
              (∑ p ∈ P.verts, wP p) • inrVec d e (∑ q ∈ Q.verts, wQ q • q) := by
              simp only [Finset.sum_add_distrib]
              congr 1
              · rw [Finset.sum_comm]
                calc ∑ q ∈ Q.verts, ∑ p ∈ P.verts, wQ q • inlVec d e (wP p • p)
                    = ∑ q ∈ Q.verts, wQ q • inlVec d e (∑ p ∈ P.verts, wP p • p) := by
                        refine Finset.sum_congr rfl fun q _ => ?_
                        rw [← Finset.smul_sum, map_sum]
                  _ = (∑ q ∈ Q.verts, wQ q) • inlVec d e (∑ p ∈ P.verts, wP p • p) :=
                        Finset.sum_smul.symm
              · calc ∑ p ∈ P.verts, ∑ q ∈ Q.verts, wP p • inrVec d e (wQ q • q)
                    = ∑ p ∈ P.verts, wP p • inrVec d e (∑ q ∈ Q.verts, wQ q • q) := by
                        refine Finset.sum_congr rfl fun p _ => ?_
                        rw [← Finset.smul_sum, map_sum]
                  _ = (∑ p ∈ P.verts, wP p) • inrVec d e (∑ q ∈ Q.verts, wQ q • q) :=
                        Finset.sum_smul.symm
        _ = 0 := by rw [hwP_zero, hwQ_zero, map_zero, map_zero, smul_zero, smul_zero, add_zero]
  exposed := by
    intro z hz
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    obtain ⟨φP, hφP⟩ := P.exposed p hp
    obtain ⟨φQ, hφQ⟩ := Q.exposed q hq
    refine ⟨φP.comp (fstVec d e) + φQ.comp (sndVec d e), fun u hu hne => ?_⟩
    obtain ⟨⟨p', q'⟩, hp'q', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hp', hq'⟩ := Finset.mem_product.mp hp'q'
    have hfst : fstVec d e (Fin.append p q) = p := by rw [← inlVec_add_inrVec]; simp
    have hsnd : sndVec d e (Fin.append p q) = q := by rw [← inlVec_add_inrVec]; simp
    have hfst' : fstVec d e (Fin.append p' q') = p' := by rw [← inlVec_add_inrVec]; simp
    have hsnd' : sndVec d e (Fin.append p' q') = q' := by rw [← inlVec_add_inrVec]; simp
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hfst, hsnd, hfst', hsnd']
    by_cases hpne : p' = p
    · subst hpne
      have hqne : q' ≠ q := fun h => hne (by rw [h])
      linarith [hφQ q' hq' hqne]
    · by_cases hqne : q' = q
      · subst hqne
        linarith [hφP p' hp' hpne]
      · linarith [hφP p' hp' hpne, hφQ q' hq' hqne]

/-- Embedding `(p, 0, -1)` into `ℝ^(d + e + 1)` for the free join `P * Q`. -/
def joinLeft (d e : ℕ) (p : Fin d → ℝ) : Fin (d + e + 1) → ℝ :=
  Fin.snoc (inlVec d e p) (-1)

/-- Embedding `(0, q, 1)` into `ℝ^(d + e + 1)` for the free join `P * Q`. -/
def joinRight (d e : ℕ) (q : Fin e → ℝ) : Fin (d + e + 1) → ℝ :=
  Fin.snoc (inrVec d e q) 1

/-- Last coordinate `(0, 0, 1)` in `ℝ^(d + e + 1)`. -/
def joinAxis (d e : ℕ) : Fin (d + e + 1) → ℝ :=
  Fin.snoc 0 1

/-- Linear map `ℝ^(d + e) →ₗ[ℝ] ℝ^(d + e + 1)` appending `0` in the last coordinate. -/
def snocZero (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun z := Fin.snoc z 0
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  map_smul' c x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]

theorem joinLeft_eq (d e : ℕ) (p : Fin d → ℝ) :
    joinLeft d e p = snocZero (d + e) (inlVec d e p) - joinAxis d e := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [joinLeft, snocZero, joinAxis, Fin.snoc_last, Fin.snoc_castSucc]

theorem joinRight_eq (d e : ℕ) (q : Fin e → ℝ) :
    joinRight d e q = snocZero (d + e) (inrVec d e q) + joinAxis d e := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [joinRight, snocZero, joinAxis, Fin.snoc_last, Fin.snoc_castSucc]

theorem joinLeft_injective (d e : ℕ) : Function.Injective (joinLeft d e) := by
  intro p₁ p₂ h
  apply inlVec_injective d e
  funext i
  have hi := congrArg (fun z : Fin (d + e + 1) → ℝ => z i.castSucc) h
  simpa [joinLeft, Fin.snoc_castSucc] using hi

theorem joinRight_injective (d e : ℕ) : Function.Injective (joinRight d e) := by
  intro q₁ q₂ h
  apply inrVec_injective d e
  funext i
  have hi := congrArg (fun z : Fin (d + e + 1) → ℝ => z i.castSucc) h
  simpa [joinRight, Fin.snoc_castSucc] using hi

/-- **Free join** `P * Q = conv(P × {0} × {-1}, {0} × Q × {1}) ⊂ ℝ^(d + e + 1)`
(Section 2.2 of `arXiv:2611.36446v1`). -/
noncomputable def freeJoin {d e : ℕ} (P : CenteredPolytope d) (Q : CenteredPolytope e) :
    CenteredPolytope (d + e + 1) where
  verts := P.verts.image (joinLeft d e) ∪ Q.verts.image (joinRight d e)
  zero_not_mem := by
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨fun p _ h => ?_, fun q _ h => ?_⟩
    · have hl := congrArg (fun z : Fin (d + e + 1) → ℝ => z (Fin.last (d + e))) h
      simp [joinLeft, Fin.snoc_last] at hl
    · have hl := congrArg (fun z : Fin (d + e + 1) → ℝ => z (Fin.last (d + e))) h
      simp [joinRight, Fin.snoc_last] at hl
  span_eq_top := by
    obtain ⟨wP, _, hwP_sum, hwP_zero⟩ := P.strict_pos_zero
    obtain ⟨wQ, _, hwQ_sum, hwQ_zero⟩ := Q.strict_pos_zero
    let S : Set (Fin (d + e + 1) → ℝ) :=
      ((P.verts.image (joinLeft d e) ∪ Q.verts.image (joinRight d e) :
        Finset (Fin (d + e + 1) → ℝ)) : Set (Fin (d + e + 1) → ℝ))
    have haxis : joinAxis d e ∈ Submodule.span ℝ S := by
      have hcomb : ∑ q ∈ Q.verts, wQ q • joinRight d e q = joinAxis d e := by
        calc ∑ q ∈ Q.verts, wQ q • joinRight d e q
            = ∑ q ∈ Q.verts, (snocZero (d + e) (inrVec d e (wQ q • q)) + wQ q • joinAxis d e) := by
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [joinRight_eq, smul_add, map_smul, map_smul]
          _ = snocZero (d + e) (inrVec d e (∑ q ∈ Q.verts, wQ q • q)) +
                (∑ q ∈ Q.verts, wQ q) • joinAxis d e := by
                rw [Finset.sum_add_distrib, map_sum, map_sum, ← Finset.sum_smul]
          _ = joinAxis d e := by rw [hwQ_zero, map_zero, map_zero, zero_add, hwQ_sum, one_smul]
      rw [← hcomb]
      refine Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    have hleft_mem : ∀ p ∈ P.verts, snocZero (d + e) (inlVec d e p) ∈ Submodule.span ℝ S := by
      intro p hp
      have hjl : joinLeft d e p ∈ Submodule.span ℝ S := by
        apply Submodule.subset_span
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
      have heq : snocZero (d + e) (inlVec d e p) = joinLeft d e p + joinAxis d e := by
        rw [joinLeft_eq, sub_add_cancel]
      rw [heq]
      exact Submodule.add_mem _ hjl haxis
    have hright_mem : ∀ q ∈ Q.verts, snocZero (d + e) (inrVec d e q) ∈ Submodule.span ℝ S := by
      intro q hq
      have hjr : joinRight d e q ∈ Submodule.span ℝ S := by
        apply Submodule.subset_span
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
      have heq : snocZero (d + e) (inrVec d e q) = joinRight d e q - joinAxis d e := by
        rw [joinRight_eq, add_sub_cancel_right]
      rw [heq]
      exact Submodule.sub_mem _ hjr haxis
    rw [eq_top_iff]
    intro z _
    let z0 : Fin (d + e) → ℝ := Fin.init z
    have hz_eq : z = snocZero (d + e) z0 + z (Fin.last (d + e)) • joinAxis d e := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;>
        simp [snocZero, joinAxis, z0, Fin.init, Fin.snoc_last, Fin.snoc_castSucc]
    rw [hz_eq]
    apply Submodule.add_mem _ _ (Submodule.smul_mem _ _ haxis)
    rw [vec_decomp d e z0, map_add]
    apply Submodule.add_mem
    · have hx : fstVec d e z0 ∈ Submodule.span ℝ (P.verts : Set (Fin d → ℝ)) := by
        rw [P.span_eq_top]; trivial
      have hmap : snocZero (d + e) (inlVec d e (fstVec d e z0)) ∈
          (Submodule.span ℝ (P.verts : Set (Fin d → ℝ))).map
            ((snocZero (d + e)).comp (inlVec d e)) :=
        Submodule.mem_map_of_mem hx
      rw [Submodule.map_span] at hmap
      refine (Submodule.span_le.mpr ?_) hmap
      rintro _ ⟨p, hp, rfl⟩
      exact hleft_mem p hp
    · have hy : sndVec d e z0 ∈ Submodule.span ℝ (Q.verts : Set (Fin e → ℝ)) := by
        rw [Q.span_eq_top]; trivial
      have hmap : snocZero (d + e) (inrVec d e (sndVec d e z0)) ∈
          (Submodule.span ℝ (Q.verts : Set (Fin e → ℝ))).map
            ((snocZero (d + e)).comp (inrVec d e)) :=
        Submodule.mem_map_of_mem hy
      rw [Submodule.map_span] at hmap
      refine (Submodule.span_le.mpr ?_) hmap
      rintro _ ⟨q, hq, rfl⟩
      exact hright_mem q hq
  strict_pos_zero := by
    classical
    obtain ⟨wP, hwP_pos, hwP_sum, hwP_zero⟩ := P.strict_pos_zero
    obtain ⟨wQ, hwQ_pos, hwQ_sum, hwQ_zero⟩ := Q.strict_pos_zero
    have hdisj : Disjoint (P.verts.image (joinLeft d e)) (Q.verts.image (joinRight d e)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨q, _, hqeq⟩ := Finset.mem_image.mp hz2
      have hl := congrArg (fun x : Fin (d + e + 1) → ℝ => x (Fin.last (d + e))) hqeq
      simp [joinLeft, joinRight, Fin.snoc_last] at hl
      linarith
    let w : (Fin (d + e + 1) → ℝ) → ℝ := fun z =>
      if z (Fin.last (d + e)) = -1 then (1 / 2 : ℝ) * wP (fstVec d e (Fin.init z))
      else (1 / 2 : ℝ) * wQ (sndVec d e (Fin.init z))
    refine ⟨w, ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz1
        have hlast : joinLeft d e p (Fin.last (d + e)) = -1 := by simp [joinLeft, Fin.snoc_last]
        have hinit : Fin.init (joinLeft d e p) = inlVec d e p := by
          funext i; simp [joinLeft, Fin.init, Fin.snoc_castSucc]
        simp only [w, if_pos hlast, hinit, fstVec_inlVec]
        linarith [hwP_pos p hp]
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz2
        have hlast : joinRight d e q (Fin.last (d + e)) ≠ -1 := by
          simp [joinRight, Fin.snoc_last]; norm_num
        have hinit : Fin.init (joinRight d e q) = inrVec d e q := by
          funext i; simp [joinRight, Fin.init, Fin.snoc_castSucc]
        simp only [w, if_neg hlast, hinit, sndVec_inrVec]
        linarith [hwQ_pos q hq]
    · rw [Finset.sum_union hdisj]
      have h1 : ∑ z ∈ P.verts.image (joinLeft d e), w z = 1 / 2 := by
        rw [Finset.sum_image (fun a _ b _ h => joinLeft_injective d e h)]
        calc ∑ p ∈ P.verts, w (joinLeft d e p)
            = ∑ p ∈ P.verts, (1 / 2 : ℝ) * wP p := by
                refine Finset.sum_congr rfl fun p _ => ?_
                have hlast : joinLeft d e p (Fin.last (d + e)) = -1 := by simp [joinLeft, Fin.snoc_last]
                have hinit : Fin.init (joinLeft d e p) = inlVec d e p := by
                  funext i; simp [joinLeft, Fin.init, Fin.snoc_castSucc]
                simp [w, hlast, hinit]
          _ = (1 / 2 : ℝ) * ∑ p ∈ P.verts, wP p := (Finset.mul_sum _ _ _).symm
          _ = 1 / 2 := by rw [hwP_sum, mul_one]
      have h2 : ∑ z ∈ Q.verts.image (joinRight d e), w z = 1 / 2 := by
        rw [Finset.sum_image (fun a _ b _ h => joinRight_injective d e h)]
        calc ∑ q ∈ Q.verts, w (joinRight d e q)
            = ∑ q ∈ Q.verts, (1 / 2 : ℝ) * wQ q := by
                refine Finset.sum_congr rfl fun q _ => ?_
                have hlast : joinRight d e q (Fin.last (d + e)) ≠ -1 := by
                  simp [joinRight, Fin.snoc_last]; norm_num
                have hinit : Fin.init (joinRight d e q) = inrVec d e q := by
                  funext i; simp [joinRight, Fin.init, Fin.snoc_castSucc]
                simp [w, hlast, hinit]
          _ = (1 / 2 : ℝ) * ∑ q ∈ Q.verts, wQ q := (Finset.mul_sum _ _ _).symm
          _ = 1 / 2 := by rw [hwQ_sum, mul_one]
      linarith
    · rw [Finset.sum_union hdisj]
      have h1 : ∑ z ∈ P.verts.image (joinLeft d e), w z • z = -(1 / 2 : ℝ) • joinAxis d e := by
        rw [Finset.sum_image (fun a _ b _ h => joinLeft_injective d e h)]
        calc ∑ p ∈ P.verts, w (joinLeft d e p) • joinLeft d e p
            = ∑ p ∈ P.verts, ((1 / 2 : ℝ) • snocZero (d + e) (inlVec d e (wP p • p)) -
                ((1 / 2 : ℝ) * wP p) • joinAxis d e) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                have hlast : joinLeft d e p (Fin.last (d + e)) = -1 := by simp [joinLeft, Fin.snoc_last]
                have hinit : Fin.init (joinLeft d e p) = inlVec d e p := by
                  funext i; simp [joinLeft, Fin.init, Fin.snoc_castSucc]
                have hw_eq : w (joinLeft d e p) = (1 / 2 : ℝ) * wP p := by
                  simp [w, hlast, hinit]
                rw [hw_eq, joinLeft_eq, smul_sub, map_smul, map_smul, smul_smul]
          _ = (1 / 2 : ℝ) • snocZero (d + e) (inlVec d e (∑ p ∈ P.verts, wP p • p)) -
                ((1 / 2 : ℝ) * ∑ p ∈ P.verts, wP p) • joinAxis d e := by
                rw [Finset.sum_sub_distrib, ← Finset.smul_sum, map_sum, map_sum,
                  ← Finset.sum_smul, ← Finset.mul_sum]
          _ = -(1 / 2 : ℝ) • joinAxis d e := by
                rw [hwP_zero, map_zero, map_zero, smul_zero, zero_sub, hwP_sum, mul_one, neg_smul]
      have h2 : ∑ z ∈ Q.verts.image (joinRight d e), w z • z = (1 / 2 : ℝ) • joinAxis d e := by
        rw [Finset.sum_image (fun a _ b _ h => joinRight_injective d e h)]
        calc ∑ q ∈ Q.verts, w (joinRight d e q) • joinRight d e q
            = ∑ q ∈ Q.verts, ((1 / 2 : ℝ) • snocZero (d + e) (inrVec d e (wQ q • q)) +
                ((1 / 2 : ℝ) * wQ q) • joinAxis d e) := by
                refine Finset.sum_congr rfl fun q _ => ?_
                have hlast : joinRight d e q (Fin.last (d + e)) ≠ -1 := by
                  simp [joinRight, Fin.snoc_last]; norm_num
                have hinit : Fin.init (joinRight d e q) = inrVec d e q := by
                  funext i; simp [joinRight, Fin.init, Fin.snoc_castSucc]
                have hw_eq : w (joinRight d e q) = (1 / 2 : ℝ) * wQ q := by
                  simp [w, hlast, hinit]
                rw [hw_eq, joinRight_eq, smul_add, map_smul, map_smul, smul_smul]
          _ = (1 / 2 : ℝ) • snocZero (d + e) (inrVec d e (∑ q ∈ Q.verts, wQ q • q)) +
                ((1 / 2 : ℝ) * ∑ q ∈ Q.verts, wQ q) • joinAxis d e := by
                rw [Finset.sum_add_distrib, ← Finset.smul_sum, map_sum, map_sum,
                  ← Finset.sum_smul, ← Finset.mul_sum]
          _ = (1 / 2 : ℝ) • joinAxis d e := by
                rw [hwQ_zero, map_zero, map_zero, smul_zero, zero_add, hwQ_sum, mul_one]
      rw [h1, h2, neg_smul, neg_add_cancel]
  exposed := by
    let initLin : (Fin (d + e + 1) → ℝ) →ₗ[ℝ] (Fin (d + e) → ℝ) :=
      { toFun := Fin.init
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let lastLin : (Fin (d + e + 1) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z => z (Fin.last (d + e))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinit_left : ∀ p, initLin (joinLeft d e p) = inlVec d e p := fun p => by
      funext i; change Fin.init (joinLeft d e p) i = _; simp [joinLeft, Fin.init, Fin.snoc_castSucc]
    have hinit_right : ∀ q, initLin (joinRight d e q) = inrVec d e q := fun q => by
      funext i; change Fin.init (joinRight d e q) i = _; simp [joinRight, Fin.init, Fin.snoc_castSucc]
    have hlast_left : ∀ p, lastLin (joinLeft d e p) = -1 := fun p => by
      change joinLeft d e p (Fin.last (d + e)) = -1; simp [joinLeft, Fin.snoc_last]
    have hlast_right : ∀ q, lastLin (joinRight d e q) = 1 := fun q => by
      change joinRight d e q (Fin.last (d + e)) = 1; simp [joinRight, Fin.snoc_last]
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨φ, hφ⟩ := P.exposed p hp
      have hpos : 0 < φ p := P.exposed_pos hp φ hφ
      refine ⟨φ.comp ((fstVec d e).comp initLin) - lastLin, fun u hu hne => ?_⟩
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hu1
        have hpne : p' ≠ p := fun h => hne (by rw [h])
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, hinit_left, hlast_left, fstVec_inlVec]
        linarith [hφ p' hp' hpne]
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hu2
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, hinit_left, hlast_left,
          hinit_right, hlast_right, fstVec_inlVec, fstVec_inrVec, map_zero]
        linarith
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz2
      obtain ⟨φ, hφ⟩ := Q.exposed q hq
      have hpos : 0 < φ q := Q.exposed_pos hq φ hφ
      refine ⟨φ.comp ((sndVec d e).comp initLin) + lastLin, fun u hu hne => ?_⟩
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu1
        simp only [LinearMap.add_apply, LinearMap.comp_apply, hinit_right, hlast_right,
          hinit_left, hlast_left, sndVec_inrVec, sndVec_inlVec, map_zero]
        linarith
      · obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hu2
        have hqne : q' ≠ q := fun h => hne (by rw [h])
        simp only [LinearMap.add_apply, LinearMap.comp_apply, hinit_right, hlast_right, sndVec_inrVec]
        linarith [hφ q' hq' hqne]

end Operators

/-- Standard unit interval `[-1, 1] ⊂ ℝ^1`. -/
noncomputable def unitIntervalPoly : CenteredPolytope 1 where
  verts := {![1], ![-1]}
  zero_not_mem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h <;> have h0 := congrArg (fun f : Fin 1 → ℝ => f 0) h <;> norm_num at h0
  span_eq_top := by
    rw [eq_top_iff]
    intro z _
    have hz : z = z 0 • ![1] := by funext i; fin_cases i; simp
    rw [hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  strict_pos_zero := by
    refine ⟨fun _ => 1 / 2, fun _ _ => by norm_num, ?_, ?_⟩
    · have hne : (![1] : Fin 1 → ℝ) ≠ ![-1] := by
        intro h; have h0 := congrArg (fun f : Fin 1 → ℝ => f 0) h; norm_num at h0
      rw [Finset.sum_pair hne]; norm_num
    · have hne : (![1] : Fin 1 → ℝ) ≠ ![-1] := by
        intro h; have h0 := congrArg (fun f : Fin 1 → ℝ => f 0) h; norm_num at h0
      rw [Finset.sum_pair hne]
      funext i; fin_cases i; norm_num
  exposed := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · refine ⟨LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0, fun u hu hne => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact (hne rfl).elim
      · simp
    · refine ⟨-LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0, fun u hu hne => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · simp
      · exact (hne rfl).elim

/-- A centered reflexive 2D pentagon `conv((1,0), (0,1), (-1,1), (-1,-1), (1,-1))` with `5` vertices
(where both Picard rank `ρ` and facet complexity `ρ'` equal `5 - 2 = 3`) yet `freeSumRank = 1`. -/
noncomputable def pentagonPoly : CenteredPolytope 2 where
  verts := {![1, 0], ![0, 1], ![-1, 1], ![-1, -1], ![1, -1]}
  zero_not_mem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · have := congrArg (fun f : Fin 2 → ℝ => f 0) h; norm_num at this
    · have := congrArg (fun f : Fin 2 → ℝ => f 1) h; norm_num at this
    · have := congrArg (fun f : Fin 2 → ℝ => f 0) h; norm_num at this
    · have := congrArg (fun f : Fin 2 → ℝ => f 0) h; norm_num at this
    · have := congrArg (fun f : Fin 2 → ℝ => f 0) h; norm_num at this
  span_eq_top := by
    rw [eq_top_iff]
    intro z _
    have hz : z = z 0 • (![1, 0] : Fin 2 → ℝ) + z 1 • (![0, 1] : Fin 2 → ℝ) := by
      funext i; fin_cases i <;> simp
    rw [hz]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  strict_pos_zero := by
    have h01 : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
    have h02 : (![1, 0] : Fin 2 → ℝ) ≠ ![-1, 1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
    have h03 : (![1, 0] : Fin 2 → ℝ) ≠ ![-1, -1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
    have h04 : (![1, 0] : Fin 2 → ℝ) ≠ ![1, -1] := by intro h; have := congrArg (fun f => f 1) h; norm_num at this
    have h12 : (![0, 1] : Fin 2 → ℝ) ≠ ![-1, 1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
    have h13 : (![0, 1] : Fin 2 → ℝ) ≠ ![-1, -1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
    have h14 : (![0, 1] : Fin 2 → ℝ) ≠ ![1, -1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
    have h23 : (![-1, 1] : Fin 2 → ℝ) ≠ ![-1, -1] := by intro h; have := congrArg (fun f => f 1) h; norm_num at this
    have h24 : (![-1, 1] : Fin 2 → ℝ) ≠ ![1, -1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
    have h34 : (![-1, -1] : Fin 2 → ℝ) ≠ ![1, -1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
    -- Strictly positive weights `(1/7, 1/7, 2/7, 1/7, 2/7)` sum to `1` and balance to `(0, 0)`.
    let w : (Fin 2 → ℝ) → ℝ := fun v =>
      if v = ![-1, 1] ∨ v = ![1, -1] then 2 / 7 else 1 / 7
    refine ⟨w, ?_, ?_, ?_⟩
    · intro v _; simp only [w]; split_ifs <;> norm_num
    · rw [Finset.sum_insert (by simp [h01, h02, h03, h04]),
          Finset.sum_insert (by simp [h12, h13, h14]),
          Finset.sum_insert (by simp [h23, h24]),
          Finset.sum_pair h34]
      simp [w, h02, h04, h12, h14, h23.symm, h34]
      norm_num
    · rw [Finset.sum_insert (by simp [h01, h02, h03, h04]),
          Finset.sum_insert (by simp [h12, h13, h14]),
          Finset.sum_insert (by simp [h23, h24]),
          Finset.sum_pair h34]
      funext i; fin_cases i <;>
        simp [w, h02, h04, h12, h14, h23.symm, h34]
  exposed := by
    let mkLin : ℝ → ℝ → (Fin 2 → ℝ) →ₗ[ℝ] ℝ := fun a b =>
      { toFun := fun z => a * z 0 + b * z 1
        map_add' := fun x y => by simp; ring
        map_smul' := fun c x => by simp; ring }
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · refine ⟨mkLin 2 1, fun u hu hne => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      all_goals (simp [mkLin] <;> norm_num)
    · refine ⟨mkLin 1 2, fun u hu hne => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · simp [mkLin]
      · exact (hne rfl).elim
      all_goals (simp [mkLin] <;> norm_num)
    · refine ⟨mkLin (-1) 1, fun u hu hne => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · simp [mkLin]; norm_num
      · simp [mkLin]
      · exact (hne rfl).elim
      all_goals (simp [mkLin] <;> norm_num)
    · refine ⟨mkLin (-1) (-1), fun u hu hne => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · simp [mkLin]; norm_num
      · simp [mkLin]; norm_num
      · simp [mkLin]
      · exact (hne rfl).elim
      · simp [mkLin]
    · refine ⟨mkLin 1 (-1), fun u hu hne => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · simp [mkLin]
      · simp [mkLin]; norm_num
      · simp [mkLin]; norm_num
      · simp [mkLin]
      · exact (hne rfl).elim

/-- **Zhuang He Question 3.13 (`arXiv:2611.36446v1`)**. -/
def HeQuestion3_13 : Prop :=
  ∃ f : ∀ {d : ℕ}, CenteredPolytope d → ℕ,
    (∀ {d d' : ℕ} (P : CenteredPolytope d) (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d' → ℝ)),
      f (P.mapLinearEquiv e) = f P) ∧
    (∀ {d e : ℕ}, 1 ≤ d → 1 ≤ e → ∀ (P : CenteredPolytope d) (Q : CenteredPolytope e),
      f (freeSum P Q) = f P + f Q) ∧
    (∀ {d e : ℕ}, 1 ≤ d → 1 ≤ e → ¬ (d = 1 ∧ e = 1) →
      ∀ (P : CenteredPolytope d) (Q : CenteredPolytope e),
        f (cartProd P Q) = 1) ∧
    (f (cartProd unitIntervalPoly unitIntervalPoly) = 2) ∧
    (∀ {d e : ℕ} (P : CenteredPolytope d) (Q : CenteredPolytope e),
      f (freeJoin P Q) = 1) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ P : CenteredPolytope d, f P = d) ∧
    (pentagonPoly.verts.card = 5 ∧ f pentagonPoly = 1)

/-! ## Claims -/

def Claim.heQuestion3_13 : Prop :=
  HeQuestion3_13

end TruthMines.Results.PolytopeInvariants
