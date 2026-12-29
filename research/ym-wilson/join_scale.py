"""Emit one Lean source file combining the two independent research modules.

Use within the source checkout:
    python3 -B research/ym-wilson/join_scale.py > .lake/WilsonScale.lean
    lake lean .lake/WilsonScale.lean

The original declarations are left intact. Only the imports are consolidated.
"""

from pathlib import Path

ROOT = Path(__file__).resolve().parent


def combined_source() -> str:
    headers = {}
    bodies = []
    for filename in ("GaussianKernel.lean", "Continuum.lean"):
        source = (ROOT / filename).read_text(encoding="utf-8")
        head, body = source.split("/-!", 1)
        for line in head.splitlines():
            if not line or line == "module":
                continue
            public = line.startswith("public ")
            name = line.removeprefix("public ")
            if not name.startswith("import "):
                raise ValueError(f"Unrecognized import in {filename}")
            headers[name] = public or headers.get(name, False)
        bodies.append("/-!" + body.rstrip() + "\n\nend\nend\n")
    header = "\n".join(("public " if p else "") + k for k, p in headers.items())
    return "module\n\n" + header + "\n\n" + "\n".join(bodies) + BRIDGE


BRIDGE = r"""
@[expose] public section
noncomputable section

open TruthMines.Core.MeasureTheory.GaugeTheory
open Filter Topology

namespace WilsonScreening

/-- Weak coupling plus growing outer side implies vanishing mesh in
the selected units, without a plaquette hypothesis. -/
theorem weak_mesh (N : ℕ) [NeZero N] {μ ν : Fin 4} (hμν : μ ≠ ν)
    {Q : ℕ → Fin 4 → ℕ} [∀ j i, NeZero (Q j i)]
    {β : ℕ → ℝ} {R : ℕ → ℕ} {C : ℝ}
    (he : ∀ j, Even (Q j μ)) (he' : ∀ j, Even (Q j ν))
    (hm : ∀ j, R j < Q j μ) (hn : ∀ j, R j < Q j ν)
    (hβ : Tendsto β atTop atTop) (hR : Tendsto R atTop atTop) (hC : 0 < C) :
    Tendsto (fun j => selectedWidth (boxCost N (Q j) (β j) μ ν) (R j) C) atTop atTop := by
  apply selectedWidth_tendsto N hμν he he' hm hn hβ hR hC
  exact fun j h4 hb => Gaussian.plaquette_floor hb hμν (he j) h4 0

/-- Single remaining cost test for fundamental loops on finite Wilson
tori. The selected width is positive (start late) and the outer side
diverges in its units. No hypothesis of a known continuum limit. -/
theorem selected_torus_weak (N : ℕ) [NeZero N] {μ ν : Fin 4} (hμν : μ ≠ ν)
    {Q : ℕ → Fin 4 → ℕ} [∀ j i, NeZero (Q j i)]
    {β a : ℕ → ℝ} {p R : ℕ → ℕ} {s C : ℝ}
    (he : ∀ j, Even (Q j μ)) (he' : ∀ j, Even (Q j ν))
    (hm : ∀ j, R j < Q j μ) (hn : ∀ j, R j < Q j ν)
    (hβ : ∀ j, 0 < β j) (hweak : Tendsto β atTop atTop)
    (ha : ∀ j, 0 < a j) (hp : ∀ j, a j * p j = 1)
    (hsel : ∀ j, p j = selectedWidth (boxCost N (Q j) (β j) μ ν) (R j) C)
    (hmax : Tendsto (fun j => a j * ((R j-p j:ℕ):ℝ)) atTop atTop)
    (hs : 0 < s) (hC : 0 < C)
    (hlow : ∀ j, s * (a j * ((R j-p j:ℕ):ℝ))^2 ≤
      mixedCost (boxCost N (Q j) (β j) μ ν) (p j) (R j-p j)) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ → ℝ) (τ : ℝ), StrictMono φ ∧
      Beyond (fun j => boxCost N (Q (φ j)) (β (φ j)) μ ν) (a ∘ φ) (p ∘ φ)
        (fun j => R (φ j)-p (φ j)) 0 A ∧
      0 < τ ∧ s ≤ τ ∧ τ ≤ C ∧ PhysicalRate A 0 τ ∧ PhysicalRate (fun x y => A y x) 0 τ ∧
      ∀ x y, 1 < x → 1 < y → s * (x-1) * (y-1) ≤ A x y := by
  have hpos (j : ℕ) : 0 < (p j:ℝ) := pos_of_mul_pos_right
    (show 0 < a j * p j by rw [hp]; exact one_pos) (ha j).le
  have hR : Tendsto R atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [hmax.eventually_ge_atTop (n:ℝ)] with j hj
    have h1 : a j ≤ 1 := by
      calc
        _ = a j * 1 := (mul_one _).symm
        _ ≤ a j * p j := mul_le_mul_of_nonneg_left
          (by exact_mod_cast (show 1 ≤ p j by exact_mod_cast hpos j)) (ha j).le
        _ = 1 := hp j
    have h2 := hj.trans (mul_le_of_le_one_left (Nat.cast_nonneg (R j-p j)) h1)
    exact (show n ≤ R j-p j by exact_mod_cast h2).trans (Nat.sub_le _ _)
  have ht : Tendsto p atTop atTop :=
    (weak_mesh N hμν he he' hm hn hweak hR hC).congr (fun j => (hsel j).symm)
  have hz : Tendsto a atTop (𝓝 0) := by
    have h : Tendsto (fun j => 1 / (p j:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
    exact h.congr (fun j => ((eq_div_iff (hpos j).ne').mpr (hp j)).symm)
  exact selected_torus N hμν he he' hm hn hβ ha hz hp hsel hmax hs hC.le hlow

end WilsonScreening
end
end
"""

if __name__ == "__main__":
    print(combined_source(), end="")
