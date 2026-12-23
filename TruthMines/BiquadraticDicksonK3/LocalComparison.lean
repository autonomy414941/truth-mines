module

public import TruthMines.BiquadraticDicksonK3.Separation
public import TruthMines.BiquadraticDicksonK3.TensorSplit
import Mathlib.Tactic.NormNum

/-!
# A field at one prime, four distinct linear factors at the other

The same 449-adic embedding works for every positive power. The input
is given by the two character sums, via their real coordinates. We
make no use of a choice of Frobenius lifts in the algebraic statement.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

open Polynomial PadicInt

variable {K : Type*} [Field K]

def spectrum (u v : Coordinates) (p n : ℕ) (x y : K) : K[X] :=
  tensorPoly (powerTrace (u.atPoint x y) (2*p) n) (powerTrace (v.atPoint x y) (2*p) n)

theorem spectrum_roots {u v : Coordinates} {p n : ℕ} {x y r s : K}
    (hp : 2*(p:K) ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hu : r+r⁻¹ = u.atPoint x y / (2*p)) (hv : s+s⁻¹ = v.atPoint x y / (2*p)) :
    spectrum u v p n x y =
      (X-C (r^n*s^n)) * (X-C (r^n*(s^n)⁻¹)) *
        (X-C ((r^n)⁻¹*s^n)) * (X-C ((r^n)⁻¹*(s^n)⁻¹)) := by
  rw [spectrum, power_formula hp hr hu, power_formula hp hs hv]
  exact tensor_roots (pow_ne_zero _ hr) (pow_ne_zero _ hs)

variable {x y : ℤ_[449]} {n : ℕ}

namespace Place449

theorem roots (h : Place449 x y) :
    (x : ℚ_[449])^2 = 2 ∧ (y : ℚ_[449])^2 = 5 := by
  rw [← coe_pow, ← coe_pow, h.sqx, h.sqy, coe2, coe5]
  exact ⟨rfl,rfl⟩

theorem irreducible (h : Place449 x y) (hn : 0 < n) :
    Irreducible (spectrum first41 second41 41 n (x : ℚ_[449]) (y : ℚ_[449])) := by
  obtain ⟨ha,hb,hc⟩ := h.independent
  obtain ⟨hu,hv⟩ := persist41 h.roots.1 h.roots.2 hn
  simp only [Coordinates.disc, Nat.cast_ofNat] at ha hb hc
  have hm : (2:ℚ_[449])*41 ≠ 0 := by norm_num
  simp only [spectrum, Nat.cast_ofNat]
  exact tensor_irreducible (preserve_nonsquare hm ha hu) (preserve_nonsquare hm hb hv)
    (preserve_independence hm hc hu hv)

theorem units (h : Place449 x y) :
    first281.disc 281 (x : ℚ_[449]) (y : ℚ_[449]) ≠ 0 ∧
    second281.disc 281 (x : ℚ_[449]) (y : ℚ_[449]) ≠ 0 := by
  rw [← cast_disc, ← cast_disc, coe_ne_zero, coe_ne_zero]
  constructor <;> intro he
  · have v := congrArg (toZMod (p := 449)) he
    rw [map_disc, h.rx, h.ry, map_zero] at v
    exact (by decide +kernel : first281.disc 281 (419 : ZMod 449) 118 ≠ 0) v
  · have v := congrArg (toZMod (p := 449)) he
    rw [map_disc, h.rx, h.ry, map_zero] at v
    exact (by decide +kernel : second281.disc 281 (419 : ZMod 449) 118 ≠ 0) v

theorem split_separable (h : Place449 x y) (hn : 0 < n) :
    let F := spectrum first281 second281 281 n (x : ℚ_[449]) (y : ℚ_[449])
    F.Splits ∧ F.Separable := by
  obtain ⟨ha,hb⟩ := h.split
  obtain ⟨ha',hb'⟩ := h.units
  obtain ⟨hu,hv⟩ := persist281 h.roots.1 h.roots.2 hn
  simp only [Coordinates.disc, Nat.cast_ofNat] at ha hb ha' hb'
  have hm : (2:ℚ_[449])*281 ≠ 0 := by norm_num
  simp only [spectrum, Nat.cast_ofNat]
  exact tensor_split (preserve_square hm ha) (preserve_square hm hb)
    (preserve_nonzero hm ha' hu) (preserve_nonzero hm hb' hv) (separate281 h.roots.1 h.roots.2 hn)

end Place449

theorem two_prime_comparison :
    ∃ x y : ℚ_[449], x^2 = 2 ∧ y^2 = 5 ∧ ∀ n : ℕ, 0 < n →
      Irreducible (spectrum first41 second41 41 n x y) ∧
      (spectrum first281 second281 281 n x y).Splits ∧
      (spectrum first281 second281 281 n x y).Separable := by
  obtain ⟨x,y,h⟩ := lift449
  exact ⟨x,y,h.roots.1,h.roots.2,fun _ hn => ⟨h.irreducible hn,h.split_separable hn⟩⟩

end Sample


end TruthMines.BiquadraticDicksonK3
