module

public import TruthMines.Results.ModularSwitch.Character
public import TruthMines.Results.ModularSwitch.Recover
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# One fixed list of frequencies for every table on a gate output
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

open scoped Pointwise

variable {K : Type} [Field K] {m N s r b : ℕ} [NeZero m] {ζ : K}

theorem list_mul (h : IsPrimitiveRoot ζ m)
    {f g : Point N → K} {S T : Finset (Freq N m)}
    (hf : InList (wave ζ) S f) (hg : InList (wave ζ) T g) :
    InList (wave ζ) (S+T) (fun x => f x * g x) := by
  apply hf.mul hg
  intro i hi j hj
  rw [wave_add h]
  exact .gen _ (add_mem_add hi hj)

def lengths (h : IsPrimitiveRoot ζ m) {S : Finset (Freq N m)} (h0 : 0 ∈ S) :
    Filtration (Point N) K where
  mem d f := InList (wave ζ) (d • S) f
  constant c := by
    have h1 := InList.scale c (InList.gen (a := wave ζ) (S := (0:ℕ) • S) 0
      (zero_mem_nsmul h0))
    simpa using h1
  mono := by
    intro d e f hde hf
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hde
    rw [add_smul]
    apply hf.mono
    intro x hx
    simpa using (add_mem_add hx (zero_mem_nsmul (n := k) h0))
  add hf hg := hf.add hg
  mul hf hg := by rw [add_smul]; exact list_mul h hf hg

def basic (C : Bank N s m) : Finset (Freq N m) :=
  insert 0 (univ.image (fun a : Fin s × ZMod m => fun j => a.2 * C.weight a.1 j))

theorem basic_card (C : Bank N s m) : (basic C).card ≤ 1+s*m := by
  unfold basic
  apply (card_insert_le _ _).trans
  rw [add_comm]
  exact Nat.add_le_add_left (card_image_le.trans (by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card])) _

theorem basic_zero (C : Bank N s m) : 0 ∈ basic C := mem_insert_self _ _

theorem basic_delta (h : IsPrimitiveRoot ζ m) (hm : (m:K) ≠ 0) (C : Bank N s m)
    (i : Fin s) (u : ZMod m) :
    InList (wave ζ) (basic C) (fun x =>
      if C.shift i + ∑ j ∈ x, C.weight i j = u then 1 else 0) := by
  let F := fun v : ZMod m => fun x : Point N =>
    charVal ζ (v*(C.shift i-u)) * wave ζ (fun j => v*C.weight i j) x
  have hf (v : ZMod m) : InList (wave ζ) (basic C) (F v) :=
    .scale _ (.gen _ (mem_insert_of_mem (mem_image.mpr ⟨(i,v), mem_univ _, rfl⟩)))
  have he (x : Point N) : (m:K)⁻¹ * ∑ v, F v x =
      if C.shift i + ∑ j ∈ x, C.weight i j = u then 1 else 0 := by
    have he' (v : ZMod m) : F v x = charVal ζ (v*(C.shift i + ∑ j ∈ x, C.weight i j - u)) := by
      unfold F wave
      rw [← char_add h, ← mul_sum]
      congr 1
      ring
    simp only [he', char_orthogonal h, sub_eq_zero]
    split <;> simp [hm]
  simp_rw [← he]
  exact .scale _ (InList.sum fun v _ => hf v)

theorem basic_table (h : IsPrimitiveRoot ζ m) (hm : (m:K) ≠ 0) (C : Bank N s m)
    (i : Fin s) (g : ℕ → K) :
    (lengths h (basic_zero C)).mem 1 (fun x => g (contribution C i x)) := by
  change InList (wave ζ) ((1:ℕ) • basic C) _
  rw [one_smul]
  have hsum := InList.sum (s := univ) (fun u _ =>
    InList.scale (g (C.table i u)) (basic_delta h hm C i u))
  simpa [mul_ite, contribution] using hsum

def entrySet (C : Bank N s m) (L : ℕ) : Finset (Freq N m) := (L-1) • basic C

theorem entry_table [Fact r.Prime] [CharP K r] (h : IsPrimitiveRoot ζ m) (hm : (m:K) ≠ 0)
    (C : Bank N s m) (F : ZMod (r^b) → K) :
    InList (wave ζ) (entrySet C (r^b)) (fun x => F (C.total x : ZMod (r^b))) := by
  have hsum := (lengths h (basic_zero C)).residue (s := univ) (w := contribution C)
    (d := 1) (fun i _ g => basic_table h hm C i g) F
  rw [mul_one] at hsum
  exact hsum


end TruthMines.Results.ModularSwitch
