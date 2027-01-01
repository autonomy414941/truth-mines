module

public import TruthMines.Results.HaemersProduct.Product
import Mathlib.Algebra.Module.Submodule.Union

/-! Common complements, slicing disjoint pairs and projecting them to a fitting representation. -/

@[expose] public noncomputable section

open scoped Classical
open Module Submodule
namespace TruthMines.Results.HaemersProduct
open TruthMines.Core.Combinatorics.FractionalHaemers

section Slicing
variable {V : Type} {L E : Type*} [Field L] [Infinite L]
  [AddCommGroup E] [Module L E] [FiniteDimensional L E] [Fintype V] [Nonempty V]

/-- Simultaneously complement finitely many spaces of equal dimension. -/
theorem common_complement (X : V → Submodule L E) {d : ℕ}
    (hd : ∀ i, finrank L (X i) = d) :
    ∃ W : Submodule L E, ∀ i, IsCompl (X i) W := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have grow (k : ℕ) (hk : k + d ≤ finrank L E) :
      ∃ W : Submodule L E, finrank L W = k ∧ ∀ i, finrank L ↥(X i ⊔ W) = k + d := by
    induction k with
    | zero => exact ⟨⊥, by simp, fun i => by rw [sup_bot_eq, hd, zero_add]⟩
    | succ k ih =>
      obtain ⟨W, hw, h⟩ := ih (by omega)
      obtain ⟨z, hz⟩ := exists_forall_notMem_of_forall_ne_top (fun i => X i ⊔ W) (by
        intro i he
        have hi := h i
        rw [he, finrank_top] at hi
        omega)
      have hwz : z ∉ W := fun h' => hz v ((show W ≤ X v ⊔ W from le_sup_right) h')
      have hn : z ≠ 0 := fun he => hwz (he ▸ W.zero_mem)
      have step (U : Submodule L E) (hu : z ∉ U) :
          finrank L ↥(U ⊔ L ∙ z) = finrank L U + 1 := by
        have e := finrank_sup_add_finrank_inf_eq U (L ∙ z)
        rwa [((disjoint_span_singleton' hn).mpr hu).eq_bot, finrank_bot, add_zero,
          finrank_span_singleton hn] at e
      refine ⟨W ⊔ L ∙ z, (step W hwz).trans (by rw [hw]), fun i => ?_⟩
      rw [← sup_assoc, step _ (hz i), h]
      omega
  have hle : d ≤ finrank L E := (hd v) ▸ (X v).finrank_le
  obtain ⟨W, hw, h⟩ := grow (finrank L E - d) (by omega)
  refine ⟨W, fun i => ?_⟩
  have hf := (h i).trans (Nat.sub_add_cancel hle)
  refine ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp ?_), codisjoint_iff.mpr
    (eq_top_of_finrank_eq hf)⟩
  have e := finrank_sup_add_finrank_inf_eq (X i) W
  rw [hf, hd, hw] at e
  omega

/-- Slicing away the common amount of overlap retains all dimensions
outside the overlap on both sides of the incidence constraints. -/
theorem slice_pair (X S : V → Submodule L E) {x s b : ℕ}
    (hx : ∀ v, finrank L (X v) = x) (hs : ∀ v, finrank L (S v) = s)
    (hb : ∀ v, finrank L ↥(X v ⊓ S v) = b) :
    ∃ W : Submodule L E, ∀ v, finrank L ↥(X v ⊓ W) = x - b ∧
      finrank L ↥(S v ⊓ W) = s - b ∧ Disjoint (X v ⊓ W) (S v ⊓ W) := by
  obtain ⟨W, h⟩ := common_complement (fun i => X i ⊓ S i) hb
  refine ⟨W, fun i => ?_⟩
  have cut (P : Submodule L E) (hp : X i ⊓ S i ≤ P) :
      finrank L ↥(P ⊓ W) = finrank L P - b := by
    have e := finrank_sup_add_finrank_inf_eq P W
    have hw := finrank_add_eq_of_isCompl (h i)
    rw [hb] at hw
    have ht : P ⊔ W = ⊤ := top_unique ((h i).sup_eq_top.ge.trans (sup_le_sup hp le_rfl))
    rw [ht, finrank_top] at e
    omega
  refine ⟨(cut _ inf_le_left).trans (by rw [hx]), (cut _ inf_le_right).trans (by rw [hs]), ?_⟩
  exact disjoint_def.mpr fun z hz hy => disjoint_def.mp (h i).disjoint z ⟨hz.1, hy.1⟩ hz.2

end Slicing

variable {V : Type} {L E : Type*} [Field L]
  [AddCommGroup E] [Module L E] [FiniteDimensional L E] {G : SimpleGraph V}

theorem projected_pair {a n : ℕ} (X S : Submodule L E) (hx : finrank L X = a)
    (hs : Disjoint X S) (p : E →ₗ[L] (Fin n → L)) (hp : Disjoint (X ⊔ S) (LinearMap.ker p)) :
    ∃ (f : (Fin a → L) →ₗ[L] E) (g : (Fin n → L) →ₗ[L] (Fin a → L)),
      LinearMap.range f = X ∧ g ∘ₗ (p ∘ₗ f) = LinearMap.id ∧ S ≤ LinearMap.ker (g ∘ₗ p) := by
  let e := LinearEquiv.ofFinrankEq (Fin a → L) X (R := L) (by
    rw [finrank_pi, Fintype.card_fin, hx])
  let f := X.subtype ∘ₗ e.toLinearMap
  let q := (S.map p).mkQ
  have inj : LinearMap.ker (q ∘ₗ (p ∘ₗ f)) = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun z hz => ?_
    have hm : p (f z) ∈ S.map p := by
      rw [← (S.map p).ker_mkQ, LinearMap.mem_ker]
      exact hz
    obtain ⟨y, hy, he⟩ := hm
    have hz' : f z ∈ X := (e z).property
    have eq := sub_eq_zero.mp (disjoint_def.mp hp (f z - y)
      (sub_mem_sup hz' hy) (by rw [LinearMap.mem_ker, map_sub, he, sub_self]))
    exact e.injective (by
      rw [map_zero]
      exact Subtype.ext (disjoint_def.mp hs (f z) hz' (eq.symm ▸ hy)))
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  refine ⟨f, g ∘ₗ q, ?_, hg, ?_⟩
  · unfold f
    rw [LinearMap.range_comp,
      LinearMap.range_eq_top.mpr e.surjective, Submodule.map_top, range_subtype]
  · intro y hy
    have hq : q (p y) = 0 := by
      rw [← LinearMap.mem_ker, ker_mkQ]
      exact ⟨y, hy, rfl⟩
    change g (q (p y)) = 0
    rw [hq, map_zero]

theorem project_rep [Fintype V] [Nonempty V] [Infinite L]
    (X S : V → Submodule L E) {a b : ℕ}
    (h : ∀ v, finrank L (X v) = a ∧ finrank L (S v) = b ∧ Disjoint (X v) (S v))
    (hedge : ∀ {u v}, G.Adj u v → X v ≤ S u) :
    Nonempty (Rep G L (Fin a) (Fin (a + b))) := by
  have hr (v : V) : finrank L ↥(X v ⊔ S v) = a + b := by
    have t := finrank_sup_add_finrank_inf_eq (X v) (S v)
    rwa [(h v).2.2.eq_bot, finrank_bot, add_zero, (h v).1, (h v).2.1] at t
  obtain ⟨W, hw⟩ := common_complement (fun v => X v ⊔ S v) hr
  obtain ⟨v⟩ := ‹Nonempty V›
  have hn := finrank_add_eq_of_isCompl (hw v)
  rw [hr] at hn
  let e := LinearEquiv.ofFinrankEq (E ⧸ W) (Fin (a+b) → L) (R := L) (by
    rw [finrank_pi, Fintype.card_fin]
    exact Nat.add_right_cancel (W.finrank_quotient_add_finrank.trans hn.symm))
  let p := e.toLinearMap ∘ₗ W.mkQ
  have hp : LinearMap.ker p = W := by
    ext z
    change e (W.mkQ z) = 0 ↔ _
    rw [e.map_eq_zero_iff, ← LinearMap.mem_ker, ker_mkQ]
  choose f g hf hg hz using fun i => projected_pair (X i) (S i) (h i).1 (h i).2.2 p
    (by rw [hp]; exact (hw i).disjoint)
  refine ⟨{
    X := fun i => LinearMap.toMatrix' (p ∘ₗ f i)
    Y := fun i => LinearMap.toMatrix' (g i)
    self := fun i => by rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
    edge := ?_ }⟩
  intro i j hij
  have he : g i ∘ₗ (p ∘ₗ f j) = 0 := by
    refine LinearMap.ext fun z => hz i (hedge hij ?_)
    rw [← hf]
    exact ⟨z, rfl⟩
  rw [← LinearMap.toMatrix'_comp, he, map_zero]

end TruthMines.Results.HaemersProduct
