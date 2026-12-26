module

public import TruthMines.Results.SphericalPoints.Unique

/-!
# The ring of functions with bounded denominators
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {ι : Type*}

def Clears (d : ℕ) (r : ℚ) : Prop := ∃ z : ℤ, (d : ℚ)*r = z

def boundedDen (ι : Type*) : Subring (ι → ℚ) where
  carrier := {f | ∃ d : ℕ, 0 < d ∧ ∀ t, Clears d (f t)}
  zero_mem' := ⟨1,by decide,fun t => ⟨0,by simp⟩⟩
  one_mem' := ⟨1,by decide,fun t => ⟨1,by simp⟩⟩
  add_mem' {f g} hf hg := by
    obtain ⟨d,hd,hf⟩ := hf
    obtain ⟨e,he,hg⟩ := hg
    refine ⟨d*e, Nat.mul_pos hd he, fun t => ?_⟩
    obtain ⟨a,ha⟩ := hf t
    obtain ⟨b,hb⟩ := hg t
    refine ⟨e*a+d*b, ?_⟩
    rw [Pi.add_apply]
    push_cast
    linear_combination (e : ℚ)*ha + (d : ℚ)*hb
  neg_mem' {f} hf := by
    obtain ⟨d,hd,hf⟩ := hf
    refine ⟨d,hd,fun t => ?_⟩
    obtain ⟨a,ha⟩ := hf t
    exact ⟨-a, by rw [Pi.neg_apply, mul_neg, ha, Int.cast_neg]⟩
  mul_mem' {f g} hf hg := by
    obtain ⟨d,hd,hf⟩ := hf
    obtain ⟨e,he,hg⟩ := hg
    refine ⟨d*e, Nat.mul_pos hd he, fun t => ?_⟩
    obtain ⟨a,ha⟩ := hf t
    obtain ⟨b,hb⟩ := hg t
    refine ⟨a*b, ?_⟩
    rw [Pi.mul_apply, Nat.cast_mul, Int.cast_mul, mul_mul_mul_comm, ha, hb]

lemma boundedDen_divides (ι : Type*) : DividesNat (boundedDen ι) := by
  intro n hn a ha
  obtain ⟨d,hd,h⟩ := ha
  refine ⟨d*n,Nat.mul_pos hd hn,fun t => ?_⟩
  obtain ⟨z,hz⟩ := h t
  exact ⟨z, by simpa [Nat.cast_mul,mul_assoc] using hz⟩

lemma boundedDen_int (f : ι → ℤ) : (fun t => (f t : ℚ)) ∈ boundedDen ι :=
  ⟨1,by decide,fun t => ⟨f t, by simp⟩⟩

lemma Clears.dvd {d e : ℕ} {r : ℚ} (h : Clears d r) (he : d ∣ e) : Clears e r := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨a,rfl⟩ := he
  refine ⟨z*a, ?_⟩
  push_cast
  linear_combination (a : ℚ)*hz

lemma boundedDen_spans (x : ι → Slot → ℤ) (hc : ∀ t, IsCoprime (x t .a) (x t .b)) :
    Spans (boundedDen ι) (fun i t => (x t i : ℚ)) := by
  intro z hz
  have hh (t : ι) : ∃ a b : ℤ, a*x t .a^2+b*x t .b^2 = 1 := (hc t).pow
  choose a b hab using hh
  have hw := (boundedDen ι).add_mem ((boundedDen ι).mul_mem (boundedDen_int a) (hz .a))
    ((boundedDen ι).mul_mem (boundedDen_int b) (hz .b))
  convert hw using 1
  funext t
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
  have hk : (a t : ℚ)*(x t .a : ℚ)^2 + (b t : ℚ)*(x t .b : ℚ)^2 = 1 := by
    exact_mod_cast hab t
  linear_combination -z t * hk

end SphericalPoints
