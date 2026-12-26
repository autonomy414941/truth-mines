module

public import TruthMines.Results.HaemersProduct.Slice

/-! Pass from disjoint pairs of subspaces to a fitting representation.
The common projection needs to be injective only on each local sum. -/

@[expose] public noncomputable section

open scoped Classical
open Module Submodule
namespace TruthMines.Results.HaemersProduct
open MycielskiHaemers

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
