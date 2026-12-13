import Collatz.Word

/-!
The extra input wires can be prescribed by the next parity word. The one
equation below tests both words at once, without assuming either is valid.
-/
namespace Collatz

theorem continuation_iff (n w N v t : Nat) :
    (code n N = w%2^N ∧ code (orbit n N) t = v%2^t) ↔
      ∃ q, numeratorAt w N n = 2^N * decode v t + 2^(N+t) * q := by
  constructor
  · rintro ⟨a,b⟩
    have h := (code_eq_iff _ _ _).mp (b.trans (code_decode v t).symm)
    rw [Nat.mod_eq_of_lt (decode_lt _ _)] at h
    refine ⟨orbit n N / 2^t, ?_⟩
    rw [word_value a, Nat.pow_add, Nat.mul_assoc, ← Nat.mul_add,
        ← h, Nat.mod_add_div]
  · rintro ⟨q,e⟩
    rw [Nat.pow_add, Nat.mul_assoc, ← Nat.mul_add] at e
    obtain ⟨a,b⟩ := (word_boundary _ _ _ _).mp e
    rw [b, (lift (decode v t) t q).1, code_decode]
    exact ⟨a,rfl⟩

theorem code_join (n a b : Nat) :
    code n (a+b) = code n a + 2^a * code (orbit n a) b := by
  induction b with
  | zero => simp [code]
  | succ b ih =>
    rw [← Nat.add_assoc, code, ih, code.eq_2 (orbit n a) b, Nat.mul_add, Nat.pow_add,
        Nat.mul_assoc, Nat.add_assoc]
    simp only [orbit,run_add]

theorem single_continuation {x y w N v t : Nat}
    (hx : code x N = w%2^N ∧ code (orbit x N) t = v%2^t)
    (hy : code y N = w%2^N ∧ code (orbit y N) t = v%2^t) :
    x%2^(N+t) = y%2^(N+t) := by
  apply (code_eq_iff ..).mp
  rw [code_join, code_join, hx.1, hx.2, hy.1, hy.2]

end Collatz
