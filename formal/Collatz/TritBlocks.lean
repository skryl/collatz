import Collatz.TritTable

/-!
# Finite trit inequalities

The kernel checks all 826686 inequalities. A reduction covers six rows
of unit coefficients. Splitting into chunks bounds the reduction cache.
-/

namespace Collatz.Trit

set_option maxHeartbeats 10000000
set_option maxRecDepth 4000

theorem pick_checked {n : ℕ} {f : ℕ → Bool} (h : all n f = true)
    {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [show all (n+1) f = (all n f && f n) from rfl, Bool.and_eq_true] at h
    rcases eq_or_ne i n with e | e
    · simpa only [e] using h.2
    · exact ih h.1 (by omega)


private theorem more {n : ℕ} (h : all n chunk = true) (hc : chunk n = true) :
    all (n+1) chunk = true := by
  rw [show all (n+1) chunk = (all n chunk && chunk n) from rfl, Bool.and_eq_true]
  exact ⟨h,hc⟩

private theorem block00 : chunk 0 = true := by decide +kernel
private theorem block01 : chunk 1 = true := by decide +kernel
private theorem block02 : chunk 2 = true := by decide +kernel
private theorem block03 : chunk 3 = true := by decide +kernel
private theorem block04 : chunk 4 = true := by decide +kernel
private theorem block05 : chunk 5 = true := by decide +kernel
private theorem block06 : chunk 6 = true := by decide +kernel
private theorem block07 : chunk 7 = true := by decide +kernel
private theorem block08 : chunk 8 = true := by decide +kernel
private theorem block09 : chunk 9 = true := by decide +kernel
private theorem block10 : chunk 10 = true := by decide +kernel
private theorem block11 : chunk 11 = true := by decide +kernel
private theorem block12 : chunk 12 = true := by decide +kernel
private theorem block13 : chunk 13 = true := by decide +kernel
private theorem block14 : chunk 14 = true := by decide +kernel
private theorem block15 : chunk 15 = true := by decide +kernel
private theorem block16 : chunk 16 = true := by decide +kernel
private theorem block17 : chunk 17 = true := by decide +kernel
private theorem block18 : chunk 18 = true := by decide +kernel
private theorem block19 : chunk 19 = true := by decide +kernel
private theorem block20 : chunk 20 = true := by decide +kernel
private theorem block21 : chunk 21 = true := by decide +kernel
private theorem block22 : chunk 22 = true := by decide +kernel
private theorem block23 : chunk 23 = true := by decide +kernel
private theorem block24 : chunk 24 = true := by decide +kernel
private theorem block25 : chunk 25 = true := by decide +kernel
private theorem block26 : chunk 26 = true := by decide +kernel
private theorem block27 : chunk 27 = true := by decide +kernel
private theorem block28 : chunk 28 = true := by decide +kernel
private theorem block29 : chunk 29 = true := by decide +kernel
private theorem block30 : chunk 30 = true := by decide +kernel
private theorem block31 : chunk 31 = true := by decide +kernel
private theorem block32 : chunk 32 = true := by decide +kernel
private theorem block33 : chunk 33 = true := by decide +kernel
private theorem block34 : chunk 34 = true := by decide +kernel
private theorem block35 : chunk 35 = true := by decide +kernel
private theorem block36 : chunk 36 = true := by decide +kernel
private theorem block37 : chunk 37 = true := by decide +kernel
private theorem block38 : chunk 38 = true := by decide +kernel
private theorem block39 : chunk 39 = true := by decide +kernel
private theorem block40 : chunk 40 = true := by decide +kernel
private theorem block41 : chunk 41 = true := by decide +kernel
private theorem block42 : chunk 42 = true := by decide +kernel
private theorem block43 : chunk 43 = true := by decide +kernel
private theorem block44 : chunk 44 = true := by decide +kernel
private theorem block45 : chunk 45 = true := by decide +kernel
private theorem block46 : chunk 46 = true := by decide +kernel
private theorem block47 : chunk 47 = true := by decide +kernel
private theorem block48 : chunk 48 = true := by decide +kernel
private theorem block49 : chunk 49 = true := by decide +kernel
private theorem block50 : chunk 50 = true := by decide +kernel
private theorem block51 : chunk 51 = true := by decide +kernel
private theorem block52 : chunk 52 = true := by decide +kernel
private theorem block53 : chunk 53 = true := by decide +kernel
private theorem block54 : chunk 54 = true := by decide +kernel
private theorem block55 : chunk 55 = true := by decide +kernel
private theorem block56 : chunk 56 = true := by decide +kernel
private theorem block57 : chunk 57 = true := by decide +kernel
private theorem block58 : chunk 58 = true := by decide +kernel
private theorem block59 : chunk 59 = true := by decide +kernel
private theorem block60 : chunk 60 = true := by decide +kernel
private theorem block61 : chunk 61 = true := by decide +kernel
private theorem block62 : chunk 62 = true := by decide +kernel
private theorem block63 : chunk 63 = true := by decide +kernel
private theorem block64 : chunk 64 = true := by decide +kernel
private theorem block65 : chunk 65 = true := by decide +kernel
private theorem block66 : chunk 66 = true := by decide +kernel
private theorem block67 : chunk 67 = true := by decide +kernel
private theorem block68 : chunk 68 = true := by decide +kernel
private theorem block69 : chunk 69 = true := by decide +kernel
private theorem block70 : chunk 70 = true := by decide +kernel
private theorem block71 : chunk 71 = true := by decide +kernel
private theorem block72 : chunk 72 = true := by decide +kernel
private theorem block73 : chunk 73 = true := by decide +kernel
private theorem block74 : chunk 74 = true := by decide +kernel
private theorem block75 : chunk 75 = true := by decide +kernel
private theorem block76 : chunk 76 = true := by decide +kernel
private theorem block77 : chunk 77 = true := by decide +kernel
private theorem block78 : chunk 78 = true := by decide +kernel
private theorem block79 : chunk 79 = true := by decide +kernel
private theorem block80 : chunk 80 = true := by decide +kernel

theorem checked {i : ℕ} (hi : i < 81) : chunk i = true := by
  have h0 : all 0 chunk = true := rfl
  have h1 := more h0 block00
  have h2 := more h1 block01
  have h3 := more h2 block02
  have h4 := more h3 block03
  have h5 := more h4 block04
  have h6 := more h5 block05
  have h7 := more h6 block06
  have h8 := more h7 block07
  have h9 := more h8 block08
  have h10 := more h9 block09
  have h11 := more h10 block10
  have h12 := more h11 block11
  have h13 := more h12 block12
  have h14 := more h13 block13
  have h15 := more h14 block14
  have h16 := more h15 block15
  have h17 := more h16 block16
  have h18 := more h17 block17
  have h19 := more h18 block18
  have h20 := more h19 block19
  have h21 := more h20 block20
  have h22 := more h21 block21
  have h23 := more h22 block22
  have h24 := more h23 block23
  have h25 := more h24 block24
  have h26 := more h25 block25
  have h27 := more h26 block26
  have h28 := more h27 block27
  have h29 := more h28 block28
  have h30 := more h29 block29
  have h31 := more h30 block30
  have h32 := more h31 block31
  have h33 := more h32 block32
  have h34 := more h33 block33
  have h35 := more h34 block34
  have h36 := more h35 block35
  have h37 := more h36 block36
  have h38 := more h37 block37
  have h39 := more h38 block38
  have h40 := more h39 block39
  have h41 := more h40 block40
  have h42 := more h41 block41
  have h43 := more h42 block42
  have h44 := more h43 block43
  have h45 := more h44 block44
  have h46 := more h45 block45
  have h47 := more h46 block46
  have h48 := more h47 block47
  have h49 := more h48 block48
  have h50 := more h49 block49
  have h51 := more h50 block50
  have h52 := more h51 block51
  have h53 := more h52 block52
  have h54 := more h53 block53
  have h55 := more h54 block54
  have h56 := more h55 block55
  have h57 := more h56 block56
  have h58 := more h57 block57
  have h59 := more h58 block58
  have h60 := more h59 block59
  have h61 := more h60 block60
  have h62 := more h61 block61
  have h63 := more h62 block62
  have h64 := more h63 block63
  have h65 := more h64 block64
  have h66 := more h65 block65
  have h67 := more h66 block66
  have h68 := more h67 block67
  have h69 := more h68 block68
  have h70 := more h69 block69
  have h71 := more h70 block70
  have h72 := more h71 block71
  have h73 := more h72 block72
  have h74 := more h73 block73
  have h75 := more h74 block74
  have h76 := more h75 block75
  have h77 := more h76 block76
  have h78 := more h77 block77
  have h79 := more h78 block78
  have h80 := more h79 block79
  have h81 := more h80 block80
  exact pick_checked h81 hi

end Collatz.Trit
