/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SpectralRows

/-!
# Finite active fibers of the map to highest weights
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

@[expose] public def atFrequency (n : ℤ) (x : Base) : Base × ℤ := (x,orderAt x n)

@[expose] public def packet (s : Label) (n : ℤ) : Finset (Base × ℤ) :=
  (members s).image (atFrequency n)

variable {s : Label} {n : ℤ} {t : Base × ℤ} {x : Base}

public lemma tagged (n : ℤ) (x : Base) : tag (atFrequency n x) = (label x,n) := by
  simp only [tag,atFrequency,frequency,orderAt,sub_add_cancel]

public lemma untag (t : Base × ℤ) : atFrequency (tag t).2 t.1 = t := by
  simp only [tag,atFrequency,frequency,orderAt,add_sub_cancel_right]

public lemma active_lower (ht : active t) : lower (tag t).1 ≤ (tag t).2 :=
  (dominant_iff ht.1).mp ht.2

public lemma active_frequency (hx : x ∈ members s) (hn : lower s ≤ n) :
    active (atFrequency n x) := by
  obtain ⟨hi,rfl⟩ := mem_members.mp hx
  exact ⟨hi,(dominant_order hi).mpr hn⟩

public lemma mem_packet (hn : lower s ≤ n) :
    t ∈ packet s n ↔ active t ∧ tag t = (s,n) := by
  rw [packet,mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨active_frequency hy hn,by rw [tagged,(mem_members.mp hy).2]⟩
  · rintro ⟨ht,he⟩
    have hn' : (tag t).2 = n := congrArg Prod.snd he
    exact ⟨t.1,mem_members.mpr ⟨ht.1,congrArg Prod.fst he⟩,hn' ▸ untag t⟩

public lemma sum_packet {E : Type} [AddCommMonoid E] (F : Base × ℤ → E) :
    ∑ t ∈ packet s n, F t = ∑ y ∈ members s, F (atFrequency n y) :=
  sum_image (fun _ _ _ _ h => congrArg Prod.fst h)

public lemma packet_eq (hn : lower s ≤ n) :
    (blockAt (charge s n)).filter (fun j => rows (tag j).1 (tag j).2 = rows s n) =
      packet s n := by
  ext j
  rw [mem_filter,mem_block,mem_packet hn]
  constructor
  · rintro ⟨⟨hi,hd,hc⟩,hr⟩
    have htag : charge (tag j).1 (tag j).2 = charge s n :=
      (charge_eq j.1 j.2).trans hc
    have ha : active j := ⟨hi,hd⟩
    obtain ⟨h₁,h₂⟩ := recover (active_lower ha) hn htag hr
    exact ⟨ha,Prod.ext h₁ h₂⟩
  · rintro ⟨ha,he⟩
    refine ⟨⟨ha.1,ha.2,?_⟩,by rw [he]⟩
    rw [← charge_eq]
    change charge (tag j).1 (tag j).2 = _
    rw [he]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
