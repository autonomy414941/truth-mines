module

public import TruthMines.Results.PairedTrees.Candidates
public import TruthMines.Results.PairedTrees.Flux

/-! Assembling independent subtrees at one vertex. The query budget is
uniform over population sizes and all initial histories. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

namespace Population
variable {T A B : Type} {P S : T → Type} [Fintype T] [Fintype A] [Fintype B]
    {a : Model A P} {b : Model B S}

def CanForce (a : Model A P) (b : Model B S) (r : A) (v : B)
    (s : Letter T) (N : Profile A B) : Prop :=
  ∃ n : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (d : Population a b X Y)
    {ρ : ℝ} {L : ℕ}, d.Enough ρ L → 0 ≤ ρ →
    ∀ h : Log T X Y, h.length + n ≤ L →
    ∀ x : X × Y, d.left x.1 = r → d.right x.2 = v → d.Free h x s →
      Trial d.query (ρ ^ 2) (fun l => d.Keeps h l x {s} ∧ d.Forces l x s N) h n

def CanAssemble (a : Model A P) (b : Model B S) (r : A) (v : B)
    (U : Finset (Letter T)) (W : Letter T → Profile A B) : Prop :=
  ∃ n : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (d : Population a b X Y)
    {ρ : ℝ} {L : ℕ}, d.Enough ρ L → 0 ≤ ρ →
    ∀ h : Log T X Y, h.length + n ≤ L →
    ∀ x : X × Y, d.left x.1 = r → d.right x.2 = v → (∀ u ∈ U, d.Free h x u) →
      Trial d.query (ρ ^ 2) (fun l => d.Keeps h l x U ∧ ∀ u ∈ U, d.Forces l x u (W u)) h n

theorem assemble (r : A) (v : B) (U : Finset (Letter T)) (W : Letter T → Profile A B)
    (hc : ∀ s ∈ U, CanForce a b r v s (W s)) : CanAssemble a b r v U W := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    intro X Y _ _ d ρ L _ _ h _ x _ _ _
    exact .done ⟨Keeps.refl .., fun s hs => (notMem_empty s hs).elim⟩
  | @insert s U hs ih =>
    obtain ⟨n, hn⟩ := hc s (mem_insert_self ..)
    obtain ⟨m, hm⟩ := ih (fun u hu => hc u (mem_insert_of_mem hu))
    refine ⟨n + m, ?_⟩
    intro X Y _ _ d ρ L hd hp h hl x hx hy hf
    apply (hn d hd hp h (by omega) x hx hy (hf _ (mem_insert_self ..))).bind
    rintro l hlen ⟨hlk, hls⟩
    have hu : ∀ u ∈ U, d.Free l x u := by
      intro u hmem
      have hne : u ≠ s := fun he => hs (he ▸ hmem)
      exact hlk.safe x (mem_insert_self ..) u (Or.inr (by simpa)) (hf _ (mem_insert_of_mem hmem))
    apply (hm d hd hp l (by omega) x hx hy hu).imp
    rintro k ⟨hkk, hku⟩
    refine ⟨by simpa using hlk.trans hkk, ?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hls.mono hkk.pool_le
    · exact hku t ht

variable [∀ t, Fintype (P t)] [∀ t, Fintype (S t)]

theorem force_along (r : A) (v : B) (s : Letter T) (C : Blocks P S (Profile A B))
    (hc : ∀ i j, a.sees r s i → b.sees v s j → CanForce a b r v s (C s i j)) :
    CanForce a b r v s (along a b r v s C) := by
  by_cases he : ∃ i j, a.sees r s i ∧ b.sees v s j
  · obtain ⟨i, j, hi, hj⟩ := he
    rw [along_eq a b r v s hi hj]
    exact hc i j hi hj
  have hz : along a b r v s C = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    exact ite_eq_right fun h => he ⟨i, j, h⟩
  rw [hz]
  refine ⟨0, ?_⟩
  intro X Y _ _ d ρ L _ _ h _ x hx hy _
  refine .done ⟨Keeps.refl .., Forces.vacant d h ?_⟩
  rintro ⟨i, j, hi, hj⟩
  exact he ⟨i, j, hx ▸ hi, hy ▸ hj⟩

end Population

end TruthMines.Results.PairedTrees
