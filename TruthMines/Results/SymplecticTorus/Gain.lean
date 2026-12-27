module

public import TruthMines.Results.SymplecticTorus.Average
public import TruthMines.Results.SymplecticTorus.UpperCubics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


variable {k : G} {v u : V}

lemma FixedVector.returns (hv : A.FixedVector g v) (p : A.Adjacent g h)
    (e : k*g*k⁻¹ = h) : A.move g (A.ρ k v) = A.move g (A.move h v) := by
  have hc : Commute ((g*h)⁻¹*k) g := by
    change (g*h)⁻¹*k*g = g*((g*h)⁻¹*k)
    calc
      _ = (g*h)⁻¹*(k*g*k⁻¹)*k := by group
      _ = (g*h)⁻¹*((g*h)*g*(g*h)⁻¹)*k := by rw [e,p.conjugate]
      _ = _ := by group
  have he : A.ρ k v = A.ρ (g*h) v := by
    have h₀ := congrArg (A.ρ (g*h)) (hv.fixed _ hc)
    rwa [← rho_mul,mul_inv_cancel_left] at h₀
  rw [he,rho_mul, move_rho A h, map_sub, hv.self, map_sub,
    mem_perp_move.mp (mem_perp_iff.mpr hv.self),zero_sub]
  have ht := A.move_conj g g (A.move h v)
  rw [mul_inv_cancel_right,p.src.minus (A.move_mem _ _)] at ht
  rw [ht,neg_neg]

/-- Difference of two evaluations. The diagonal terms cancel summand by
summand, and only neighboring lines give a nonzero contribution. -/
def gain (A : Action G V Λ) (g k : G) (v u : V) : ℝ :=
  A.wedge g v (A.ρ k (A.J u)) (A.ρ k (A.I (A.J u))) (A.ρ k v) -
  A.wedge g v (A.ρ k u) (A.ρ k (A.I u)) (A.ρ k v)

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma gain_eq (ht : A.hasThird) (hg : A.Mirror g) (hu : u ∈ A.normal g) (k : G) (v : V) :
    A.gain g k v u =
      let r := A.move g (A.ρ k v)
      let b := A.move g (A.move (k*g*k⁻¹) v)
      (⟪u,r⟫*⟪u,b⟫ + ⟪A.I u,r⟫*⟪A.I u,b⟫ -
        (⟪A.J u,r⟫*⟪A.J u,b⟫ + ⟪A.I (A.J u),r⟫*⟪A.I (A.J u),b⟫))/2 := by
  obtain ⟨m,_,_,hm⟩ := transport ht hg k
  have he (x : V) (hx : x ∈ A.normal g) : A.move g (A.ρ k x) = (m:ℝ) • x := by
    rw [Int.cast_smul_eq_zsmul, hm _ hx]
  have hs := involutions ht hg
  rw [gain, wedge_value hs (normal_J hu) he, wedge_value hs hu he,A.J.inner_map_map]
  ring

lemma FixedVector.gain_neighbor (hv : A.FixedVector g v) (ht : A.hasThird)
    (p : A.Adjacent g h) (hn : A.move h v ≠ 0)
    (q : A.Adjacent g (k*g*k⁻¹)) :
    A.gain g k v (A.move g (A.move h v)) =
      ⟪A.move g (A.move h v), A.move g (A.move h v)⟫^2 / 2 := by
  let u := A.move g (A.move h v)
  have h₁ : ⟪A.I u,u⟫ = 0 := (real_inner_comm u _).trans (A.i_ortho u)
  have h₂ : ⟪A.J u,u⟫ = 0 := (real_inner_comm u _).trans (A.j_ortho u)
  have h₃ : ⟪A.I (A.J u),u⟫ = 0 := (real_inner_comm u _).trans (A.k_ortho u)
  dsimp only [u] at h₁ h₂ h₃
  rw [gain_eq ht hv.mirror (A.move_mem _ _)]
  dsimp only
  rw [hv.returns q (k := k) rfl]
  rcases hv.sign ht p q hn with e | e <;>
    rw [e] <;> simp only [inner_neg_right, h₁,h₂,h₃] <;> ring

lemma FixedVector.gain_nonneg (hv : A.FixedVector g v) (ht : A.hasThird)
    (p : A.Adjacent g h) (hn : A.move h v ≠ 0) (k : G) :
    0 ≤ A.gain g k v (A.move g (A.move h v)) := by
  have hk := hv.mirror.conj k
  by_cases he : A.move (k*g*k⁻¹) v = 0
  · rw [gain_eq ht hv.mirror (A.move_mem _ _)]
    simp [he]
  · rw [hv.gain_neighbor ht p hn (hv.adjacent ht hk he)]
    positivity

lemma average_ne [Fintype G] (ht : A.hasThird) (hv : A.FixedVector g v) :
    A.average g v ≠ 0 := by
  obtain ⟨h,hh,hn⟩ := hv.some_move
  have p := hv.adjacent ht hh hn
  let u := A.move g (A.move h v)
  have hu : u ≠ 0 := by
    intro e
    dsimp only [u] at e
    exact hn (by rw [← p.right _ (A.move_mem h v),e,map_zero])
  have pos : 0 < A.gain g (g*h) v u := by
    have q : A.Adjacent g ((g*h)*g*(g*h)⁻¹) := by rw [p.conjugate]; exact p
    dsimp only [u]
    rw [hv.gain_neighbor ht p hn q]
    exact div_pos (pow_pos (real_inner_self_pos.mpr hu) _) (by norm_num)
  have total : 0 < ∑ k, A.gain g k v u :=
    Finset.sum_pos' (fun k _ => hv.gain_nonneg ht p hn k) ⟨_,Finset.mem_univ _,pos⟩
  intro e
  simp only [gain, Finset.sum_sub_distrib,← average_apply, e,LinearMap.zero_apply,sub_self] at total
  exact lt_irrefl _ total

lemma third_dim [Finite G] (ht : A.hasThird) (hx : A.sector g x) :
    Module.Finite ℝ A.orbThird ∧ finrank ℝ A.orbThird = 8 ∧
    finrank ℝ A.cubics = 4 ∧ finrank ℝ A.sectorForms = 4 := by
  classical
  let := Fintype.ofFinite G
  let : AddCommGroup A.cubics := Module.addCommMonoidToAddCommGroup ℝ
  have hg : A.Mirror g := ⟨x,hx⟩
  obtain ⟨v,hv⟩ := fixed_vector ht hg
  have ⟨hm,hu⟩ := cubics_upper ht hg
  have ⟨hf,hs⟩ := sector_dim ht hx
  have hl := cubics_lower (A := A) ⟨_,A.average_mem g v⟩ (average_ne ht hv)
  have h := le_antisymm hu hl
  refine ⟨inferInstance,?_,h,hs⟩
  unfold orbThird
  rw [finrank_prod,h,hs]

end TruthMines.Results.SymplecticTorus.Action
