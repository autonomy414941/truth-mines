module

public import TruthMines.Results.ErgoregionCurrents.Polar

/-! Recover every vacuum curvature by signed null polarizations. -/
@[expose] public noncomputable section
open Finset
namespace TruthMines.Results.ErgoregionCurrents

namespace Polar

def realVec (x : ZVec) : Vec := fun a => (x a : ℝ)

private theorem ip_real (u v : ZVec) : ip (realVec u) (realVec v) = (dot u v : ℝ) := by
  norm_num [ip, Fin.sum_univ_succ, sign, dot, realVec]
  ring

def wave (n : Fin 35) : Four :=
  polarized (realVec (data n).1) (realVec (data n).2.1) (realVec (data n).2.2)

theorem wave_mode (n : Fin 35) : Mode (realVec (data n).1) (wave n) := by
  obtain ⟨_, _, _, h, u, v, p⟩ := screens n
  apply polarized_mode <;> rw [ip_real] <;> simp only [h,u,v,p, Int.cast_zero]

private theorem entry_wave (i : Fin 35) (k : Key) :
    atKey (wave i) k = (coeff (data i) k : ℝ) := by
  rcases k with ⟨a,b,c,d⟩
  simp [atKey, wave, polarized, wedge, coeff, biv, realVec]

def combine (r : Weights) : Four := (r.map fun x => (x.1 : ℝ) • wave x.2).sum

private theorem entry_combine (k : Key) (r : Weights) :
    atKey (combine r) k = (total r k : ℝ) := by
  induction r with
  | nil => simp [combine, total, atKey]
  | cons z r ih =>
    change (z.1 : ℝ) * atKey (wave z.2) k + atKey (combine r) k = _
    rw [ih, entry_wave]
    simp [total]

def unit (i : Fin 35) : Four := ((row i).1 : ℝ)⁻¹ • combine (row i).2

theorem entry_unit (i j : Fin 35) :
    atKey (unit i) (entry j) = if i = j then 1 else 0 := by
  change ((row i).1 : ℝ)⁻¹ * atKey (combine (row i).2) (entry j) = _
  rw [entry_combine, inverse]
  split
  · exact inv_mul_cancel₀ (by exact_mod_cast nonzero i)
  simp

theorem expansion {C : Four} (h : Weyl C) (S : Submodule ℝ Four)
    (hs : ∀ n, wave n ∈ S) : C ∈ S := by
  let c := fun i => atKey C (entry i)
  let D := ∑ i, c i • unit i
  have mem (L : Submodule ℝ Four) (hl : ∀ n, wave n ∈ L) : D ∈ L := by
    refine L.sum_mem fun i _ => L.smul_mem _ (L.smul_mem _ ?_)
    apply L.list_sum_mem
    intro x hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact L.smul_mem _ (hl _)
  have e : C - D = 0 := by
    refine zero_of_entries (vacuum.sub_mem h (mem vacuum fun n => (wave_mode n).1)) ?_
    intro j
    change c j - atKey D (entry j) = 0
    have eq : atKey D (entry j) = ∑ i, c i * atKey (unit i) (entry j) := by
      simp only [D, atKey, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp [eq, entry_unit]
  rw [sub_eq_zero.mp e]
  exact mem S hs

end Polar

theorem span_tangent {C : Four} (h : Weyl C) : C ∈ Submodule.span ℝ tangentModes := by
  apply Polar.expansion h
  intro n
  obtain ⟨h0, _, h4, _⟩ := Polar.screens n
  refine Submodule.subset_span ⟨_, ?_, ?_, Polar.wave_mode n⟩
  · unfold Polar.realVec
    exact_mod_cast h0
  · unfold Polar.realVec
    exact_mod_cast h4

private def σ : Equiv.Perm I := Equiv.swap 1 4

private def perm : Four →ₗ[ℝ] Four where
  toFun C := fun i j k l => C (σ i) (σ j) (σ k) (σ l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem weyl_perm {C : Four} (h : Weyl C) : Weyl (perm C) := by
  refine ⟨fun _ _ _ _ => h.alt _ _ _ _, fun _ _ _ _ => h.pair _ _ _ _,
    fun _ _ _ _ => h.cycle _ _ _ _, ?_⟩
  intro i j
  have e : ∀ a, sign a = sign (σ a) := by
    intro a
    unfold sign
    have e : σ 0 = 0 := by decide
    simp only [show σ a = 0 ↔ a = 0 by rw [← e, σ.injective.eq_iff, e]]
  change ∑ a, sign a * C (σ a) (σ j) (σ i) (σ a) = 0
  conv_lhs => arg 2; ext a; rw [e a]
  exact (Equiv.sum_comp σ (fun b => sign b * C b (σ j) (σ i) b)).trans (h.vac _ _)

theorem span_transverse {C : Four} (h : Weyl C) :
    C ∈ Submodule.span ℝ transverseModes := by
  have aux : perm C ∈ (Submodule.span ℝ transverseModes).comap perm := by
    apply Polar.expansion (weyl_perm h)
    intro n
    obtain ⟨_, ht, _⟩ := Polar.screens n
    obtain ⟨hc,hb⟩ := Polar.wave_mode n
    apply Submodule.subset_span
    refine ⟨(Polar.realVec (Polar.data n).1) ∘ σ, ?_, weyl_perm hc,
      fun a => weyl_perm (hb.slice (σ a)), fun a i j k l => hb.cycle (σ a) (σ i) (σ j) (σ k) (σ l)⟩
    change ((Polar.data n).1 1 : ℝ) ≠ 0
    exact_mod_cast ht
  change perm (perm C) ∈ Submodule.span ℝ transverseModes at aux
  have eq : perm (perm C) = C := by
    funext a i j k
    change C (σ (σ a)) (σ (σ i)) (σ (σ j)) (σ (σ k)) = _
    simp [σ]
  exact eq ▸ aux

end TruthMines.Results.ErgoregionCurrents
