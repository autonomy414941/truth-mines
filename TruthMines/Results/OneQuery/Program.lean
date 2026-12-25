-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Alphabet

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

namespace Poly

variable {A : Oracle} {X Y Z : Shape}

theorem change {f g : Map X Y} (h : Poly A X Y f) (e : ∀ n x, f n x = g n x) :
    Poly A X Y g := (funext fun n => funext (e n) : f = g) ▸ h

theorem pull {g : Map Y Z} (hg : Poly A Y Z g) :
    Poly A (X ⊗ₛ Y) Z (fun n x => g n x.2) := hg.comp (.snd .arg)

theorem lift {g : Map X Z} (hg : Poly A X Z g) :
    Poly A (X ⊗ₛ Y) Z (fun n x => g n x.1) := hg.comp (.fst .arg)

end Poly


end
end TruthMines.Results.OneQuery
