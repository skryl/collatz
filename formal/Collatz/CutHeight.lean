import Mathlib.Data.Fin.Basic

namespace Collatz.Cut.Tail

/-- Reflected height along a binary word, processing its last bit first. -/
def height : ∀ t : ℕ, (Fin t → Fin 2) → ℕ
  | 0, _ => 0
  | t+1, w =>
    let h := height t (fun i => w i.succ)
    if w 0 = 0 then h + 17 else h - 10

end Collatz.Cut.Tail
