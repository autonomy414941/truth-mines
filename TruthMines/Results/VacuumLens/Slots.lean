module

public import TruthMines.Results.VacuumLens.Dyads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the two end expansions to signed residue columns
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


open Filter Topology
open scoped Matrix

/-- At positive horizon length the two central slots are at different
points. At length zero the same two slots encode the leading and
subleading parts at a single point. -/
structure Slots where
  own : ℝ → Column
  opp : ℝ → Column

namespace Slots
variable (d : Slots)

@[expose] noncomputable def lead (h : ℝ) (i : Fin 3) : ℝ :=
  if h=0 then d.own h i-d.opp h i else 0

@[expose] noncomputable def second (h : ℝ) : Mat := Matrix.of fun i j =>
  d.lead h i*d.lead h j

@[expose] noncomputable def residue (A B : Side) (h x : ℝ) : Mat := Matrix.of fun i j =>
  (if x ∈ A.sites then d.own x i*d.own x j else 0) +
  (if h-x ∈ B.sites then (if h-x=h then -1 else 1)*d.opp (h-x) i*d.opp (h-x) j else 0)

@[expose] def supported (B : Side) (h : ℝ) : Prop :=
  ∀ j ∈ B.sites.erase h, d.opp j 0 = 0

end Slots

variable {F G : ℝ → Mat} {A B : Side} {h u v w z a α γ : ℝ}

theorem EndData.near_symm (p : EndData A h B F G u v α) (a : ℝ) :
    ∀ᶠ x in 𝓝[≠] a, (F x)ᵀ = F x :=
  (avoid_near _ a).mono p.symmetric

theorem EndData.corner_pos (p : EndData A h B F G u v α) (hh : 0 ≤ h)
    (ha : a ∈ A.sites.erase h) : h < a ∧ 0 < a := by
  have ht := lt_of_le_of_ne (p.bounds a (mem_erase.mp ha).2).1 (mem_erase.mp ha).1.symm
  exact ⟨ht,hh.trans_lt ht⟩

theorem EndData.zero_iff (p : EndData A h B F G u v α) (hh : 0 ≤ h) :
    0 ∈ A.sites ↔ h=0 :=
  ⟨fun hz => le_antisymm (p.bounds _ hz).1 hh,fun he => he ▸ p.horizon_mem⟩

namespace Expansion

variable (p : Expansion (A.poles h B) h A.offset F)

theorem ordinary (e : EndData A h B F G u v α) (hm : MinorOrder (A.poles h B) h F)
    (ha : a ∈ A.poles h B) (hn : a≠0) : ∃ c : Column, ∀ i j, p.R a i j = c i*c j := by
  simpa only [top,hn,and_false,↓reduceIte] using
    (p.leading ha).factor (e.near_symm a) (e.signs a ha) hm ha (.inl hn)

theorem central (e : EndData A h B F G u v α) (hz : h ∈ B.sites)
    (hm : MinorOrder (A.poles h B) h F) :
    ∃ m n : Column, (∀ i j, p.D i j = (if h=0 then (m i-n i)*(m j-n j) else 0)) ∧
      (∀ i j, p.R h i j = m i*m j-(if h=0 then n i*n j else 0)) ∧
      (∀ i j, p.R 0 i j = (if h=0 then m i*m j else 0)-n i*n j) := by
  have h₀ : 0 ∈ A.poles h B := Side.zero hz
  by_cases hh : h=0
  · subst h
    have hl : Leading F 0 0 p.D := by simpa [top] using p.leading h₀
    obtain ⟨m,n,hd,hr⟩ := hl.split (p.subleading h₀) (e.near_symm 0) (e.signs 0 h₀) hm h₀
    exact ⟨m,n,by simpa using hd,by simpa using hr,by simpa using hr⟩
  obtain ⟨m,h₁⟩ := p.ordinary e hm (Side.near e.horizon_mem) hh
  obtain ⟨n,h₂⟩ := (p.leading h₀).opposite (e.near_symm 0) (e.signs 0 h₀) hm h₀ hh
  exact ⟨m,n,by simp [p.extra hh,hh],by simpa [hh] using h₁,by simpa [top,hh] using h₂⟩

theorem time_zero (q : EndData B h A G F w z γ)
    (hh : 0 ≤ h) (ha : a ∈ B.sites.erase h) : p.R (h-a) 0 0 = 0 := by
  have he : h-a ≠ 0 := sub_ne_zero.mpr (q.corner_pos hh ha).1.ne
  have hl := (p.simple (Side.far (mem_erase.mp ha).2) (fun ht => he ht.2) 0 0).comp (reflect h a)
  have hv := (punctured_gap a).neg.mul (q.lapse _ ha)
  rw [neg_zero,zero_mul] at hv
  refine tendsto_nhds_unique hl (hv.congr' ?_)
  exact Eventually.of_forall fun x => by simp only [Function.comp_apply]; ring

theorem slots (e : EndData A h B F G u v α) (q : EndData B h A G F w z γ)
    (hh : 0 ≤ h) (hm : MinorOrder (A.poles h B) h F) :
    ∃ d : Slots, d.supported B h ∧ p.D = d.second h ∧
      ∀ x ∈ A.poles h B, p.R x = d.residue A B h x := by
  obtain ⟨m,n,hd,hm₁,hn₁⟩ := p.central e q.horizon_mem hm
  have ho (x : ℝ) : ∃ c : Column, x ∈ A.poles h B → x ≠ 0 →
      ∀ i j, p.R x i j = c i*c j := by
    by_cases he : x ∈ A.poles h B ∧ x ≠ 0
    · obtain ⟨c,hc⟩ := p.ordinary e hm he.1 he.2
      exact ⟨c,fun _ _ => hc⟩
    exact ⟨0,fun h₁ h₂ => (he ⟨h₁,h₂⟩).elim⟩
  choose c hc using ho
  let d : Slots := ⟨fun x => if x=h then m else c x,fun y => if y=h then n else c (h-y)⟩
  refine ⟨d,?_,?_,?_⟩
  · intro a ha
    have he : h-a ≠ 0 := sub_ne_zero.mpr (q.corner_pos hh ha).1.ne
    have ht := p.time_zero q hh ha
    rw [hc _ (Side.far (mem_erase.mp ha).2) he] at ht
    simp only [d,ite_eq_right (mem_erase.mp ha).1]
    exact (mul_eq_zero.mp ht).elim id id
  · ext i j
    by_cases h₀ : h=0 <;> simp [Slots.second,Slots.lead,d,hd,h₀]
  intro x hx
  ext i j
  by_cases ht : x ∈ A.sites
  · by_cases he : x=h
    · subst x
      by_cases hz : h=0
      · subst h
        simp [Slots.residue,d,hm₁,ht,q.horizon_mem,sub_eq_add_neg]
      have hz' := mt (q.zero_iff hh).mp hz
      simp [Slots.residue,d,hm₁,ht,hz,hz']
    have h₁ := (e.bounds x ht).1.lt_of_ne (Ne.symm he)
    have h₂ : h-x ∉ B.sites := fun ht' => by linarith [(q.bounds _ ht').1]
    simp [Slots.residue,d,ht,h₂,he,hc x hx (hh.trans_lt h₁).ne']
  have ht' : h-x ∈ B.sites := by
    by_contra hp
    exact Side.off.mpr ⟨ht,hp⟩ hx
  by_cases hz : x=0
  · subst x
    have he := mt (e.zero_iff hh).mpr ht
    simp [Slots.residue,d,ht,he,hn₁,q.horizon_mem]
  have he : h-x ≠ h := by simpa using hz
  simp [Slots.residue,d,ht,ht',he,hc x hx hz]

end Expansion

end TruthMines.Results.VacuumLens
