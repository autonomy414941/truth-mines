/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-! # The countable diagonal subsequence for expanding harmonic disks

Successive local harmonic limits can be extracted on larger disks.
The diagonal sequence has a tail contained in every chosen subsequence,
so it retains the local area and line convergence on every fixed disk. -/

@[expose] public noncomputable section
open Set Filter

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem strictMono_nat_ge_id {f:ℕ→ℕ}(hf:StrictMono f)(n:ℕ):n≤f n:=by
  induction n with
  | zero=>exact Nat.zero_le _
  | succ n ih=>exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hf (Nat.lt_succ_self n)))

/-- If each increasing subsequence admits a further subsequence with
the next local convergence property, choose one increasing sequence
whose tail is in every successive choice. -/
theorem exists_harmonic_diagonal
    (P:ℕ→(ℕ→ℕ)→Prop)
    (hP:∀ (m:ℕ) (f:ℕ→ℕ),StrictMono f→∃ g:ℕ→ℕ,StrictMono g∧P m (f∘g)):
    ∃ ψ:ℕ→ℕ,StrictMono ψ∧∀m,∃f:ℕ→ℕ,StrictMono f∧P m f∧
      ∀ᶠ n in atTop,ψ n∈Set.range f:=by
  let A:Type:={f:ℕ→ℕ // StrictMono f}
  let sel (m:ℕ)(f:A):ℕ→ℕ:=Classical.choose (hP m f.val f.property)
  have hsel(m:ℕ)(f:A):StrictMono (sel m f)∧P m (f.val∘sel m f):=
    Classical.choose_spec (hP m f.val f.property)
  let step (m:ℕ)(f:A):A:=⟨f.val∘sel m f,f.property.comp (hsel m f).1⟩
  let fs:ℕ→A:=fun n=>Nat.rec ⟨id,strictMono_id⟩ step n
  have next(m:ℕ):(fs (m+1)).val=(fs m).val∘sel m (fs m):=rfl
  have loc(m:ℕ):P m (fs (m+1)).val:=by
    rw [next]
    exact (hsel m (fs m)).2
  have sub(m:ℕ):Set.range (fs (m+1)).val⊆Set.range (fs m).val:=by
    rw [next]
    intro y hy
    obtain ⟨i,rfl⟩:=hy
    exact ⟨sel m (fs m) i,rfl⟩
  have nested:∀n m,m≤n→Set.range (fs n).val⊆Set.range (fs m).val:=by
    intro n
    induction n with
    | zero=>
      intro m hm
      have e:m=0:=by omega
      subst m
      exact Subset.rfl
    | succ n ih=>
      intro m hm
      by_cases e:m=n+1
      · subst m
        exact Subset.rfl
      · exact (sub n).trans (ih m (by omega))
  let ψ:ℕ→ℕ:=fun n=>(fs (n+1)).val n
  have hψ:StrictMono ψ:=by
    apply strictMono_nat_of_lt_succ
    intro n
    change (fs (n+1)).val n<(fs (n+2)).val (n+1)
    rw [next (n+1)]
    apply (fs (n+1)).property
    exact lt_of_lt_of_le (Nat.lt_succ_self n) (strictMono_nat_ge_id (hsel (n+1) (fs (n+1))).1 (n+1))
  refine ⟨ψ,hψ,fun m=>⟨(fs (m+1)).val,(fs (m+1)).property,loc m,?_⟩⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  exact nested (n+1) (m+1) (Nat.add_le_add_right hn 1) ⟨n,rfl⟩

/-- A tail contained in the range of a convergent increasing
subsequence has the same limiting value. This applies separately to
every fixed area integral and to every fixed line integral. -/
theorem harmonic_diagonal_tendsto {Y:Type*}{l:Filter Y}
    (F:ℕ→Y){f ψ:ℕ→ℕ}(hf:StrictMono f)(hψ:StrictMono ψ)
    (hsub:∀ᶠ n in atTop,ψ n∈Set.range f)
    (hlim:Tendsto (F∘f) atTop l):Tendsto (F∘ψ) atTop l:=by
  apply tendsto_def.2
  intro s hs
  obtain ⟨k,hk⟩:=eventually_atTop.1 (hlim.eventually hs)
  have hp:∀ᶠ n in atTop,f k≤ψ n:=hψ.tendsto_atTop.eventually (eventually_ge_atTop (f k))
  filter_upwards [hsub,hp] with n hn hg
  obtain ⟨i,hi⟩:=hn
  have hki : k ≤ i := by
    by_contra! h
    have hlt:=hf h
    rw [hi] at hlt
    exact (not_lt_of_ge hg) hlt
  change F (ψ n)∈s
  rw [←hi]
  exact hk i hki

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
