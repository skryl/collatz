import Collatz.BarrierFour

/-!
# A finite positive transfer certificate for four-copy collisions

Each lane of the table holds a positive integer. The index is read in base four,
least significant digit first, from the four odd coefficients modulo eight
(after division by two) and the target modulo four.
-/

namespace Collatz.Barrier.Four.Sharp

def packed : ℕ := 0xc3dbc4a7c3e7c4e2c4a7c431c4d0c457c3e7c4d0c350c450c4e2c457c450c3e7c4a7c431c4d0c457c431c3abc444c3bac4d0c444c450c3cdc457c3bac3cdc364c3e7c4d0c350c450c4d0c444c450c3cdc350c450c3e7c4d0c450c3cdc4d0c444c4e2c457c450c3e7c457c3bac3cdc364c450c3cdc4d0c444c3e7c364c444c3bac4a7c431c4d0c457c431c3abc444c3bac4d0c444c450c3cdc457c3bac3cdc364c431c3abc444c3bac3abc487c3bac4b8c444c3bac3e7c364c3bac4b8c364c449c4d0c444c450c3cdc444c3bac3e7c364c450c3e7c4e2c457c3cdc364c457c3bac457c3bac3cdc364c3bac4b8c364c449c3cdc364c457c3bac364c449c3bac4b8c3e7c4d0c350c450c4d0c444c450c3cdc350c450c3e7c4d0c450c3cdc4d0c444c4d0c444c450c3cdc444c3bac3e7c364c450c3e7c4e2c457c3cdc364c457c3bac350c450c3e7c4d0c450c3e7c4e2c457c3e7c4e2c3dbc4a7c4d0c457c4a7c431c450c3cdc4d0c444c3cdc364c457c3bac4d0c457c4a7c431c444c3bac431c3abc4e2c457c450c3e7c457c3bac3cdc364c450c3cdc4d0c444c3e7c364c444c3bac457c3bac3cdc364c3bac4b8c364c449c3cdc364c457c3bac364c449c3bac4b8c450c3cdc4d0c444c3cdc364c457c3bac4d0c457c4a7c431c444c3bac431c3abc3e7c364c444c3bac364c449c3bac4b8c444c3bac431c3abc3bac4b8c3abc487c652c63fc65bc64fc63fc55fc64ac588c65bc64ac640c619c64fc588c619c513c63fc55fc64ac588c55fc63fc588c64ac64ac588c619c50fc588c64ac50fc619c65bc64ac640c619c64ac588c619c50fc640c619c65bc64ac619c50fc64ac588c64fc588c619c513c588c64ac50fc619c619c50fc64ac588c513c619c588c64fc63fc55fc64ac588c55fc63fc588c64ac64ac588c619c50fc588c64ac50fc619c55fc63fc588c64ac63fc652c64fc65bc588c64fc513c619c64ac65bc619c640c64ac588c619c50fc588c64fc513c619c619c513c64fc588c50fc619c588c64ac588c64ac50fc619c64ac65bc619c640c50fc619c588c64ac619c640c64ac65bc65bc64ac640c619c64ac588c619c50fc640c619c65bc64ac619c50fc64ac588c64ac588c619c50fc588c64fc513c619c619c513c64fc588c50fc619c588c64ac640c619c65bc64ac619c513c64fc588c65bc64fc652c63fc64ac588c63fc55fc619c50fc64ac588c50fc619c588c64ac64ac588c63fc55fc588c64ac55fc63fc64fc588c619c513c588c64ac50fc619c619c50fc64ac588c513c619c588c64fc588c64ac50fc619c64ac65bc619c640c50fc619c588c64ac619c640c64ac65bc619c50fc64ac588c50fc619c588c64ac64ac588c63fc55fc588c64ac55fc63fc513c619c588c64fc619c640c64ac65bc588c64ac55fc63fc64fc65bc63fc652c487c3abc4b8c3bac3abc431c3bac444c4b8c3bac449c364c3bac444c364c3e7c3abc431c3bac444c431c4a7c457c4d0c3bac457c364c3cdc444c4d0c3cdc450c4b8c3bac449c364c3bac457c364c3cdc449c364c4b8c3bac364c3cdc3bac457c3bac444c364c3e7c444c4d0c3cdc450c364c3cdc3bac457c3e7c450c457c4e2c3abc431c3bac444c431c4a7c457c4d0c3bac457c364c3cdc444c4d0c3cdc450c431c4a7c457c4d0c4a7c3dbc4e2c3e7c457c4e2c3e7c450c4d0c3e7c450c350c3bac457c364c3cdc457c4e2c3e7c450c364c3e7c3bac444c3cdc450c444c4d0c444c4d0c3cdc450c4d0c3e7c450c350c3cdc450c444c4d0c450c350c4d0c3e7c4b8c3bac449c364c3bac457c364c3cdc449c364c4b8c3bac364c3cdc3bac457c3bac457c364c3cdc457c4e2c3e7c450c364c3e7c3bac444c3cdc450c444c4d0c449c364c4b8c3bac364c3e7c3bac444c4b8c3bac487c3abc3bac444c3abc431c364c3cdc3bac457c3cdc450c444c4d0c3bac444c3abc431c457c4d0c431c4a7c3bac444c364c3e7c444c4d0c3cdc450c364c3cdc3bac457c3e7c450c457c4e2c444c4d0c3cdc450c4d0c3e7c450c350c3cdc450c444c4d0c450c350c4d0c3e7c364c3cdc3bac457c3cdc450c444c4d0c3bac444c3abc431c457c4d0c431c4a7c3e7c450c457c4e2c450c350c4d0c3e7c457c4d0c431c4a7c4e2c3e7c4a7c3dbc5b5c5afc5c9c5ffc5afc671c5dac6a4c5c9c5dac573c599c5ffc6a4c599c6bcc5afc671c5dac6a4c671c5afc6a4c5dac5dac6a4c599c698c6a4c5dac698c599c5c9c5dac573c599c5dac6a4c599c698c573c599c5c9c5dac599c698c5dac6a4c5ffc6a4c599c6bcc6a4c5dac698c599c599c698c5dac6a4c6bcc599c6a4c5ffc5afc671c5dac6a4c671c5afc6a4c5dac5dac6a4c599c698c6a4c5dac698c599c671c5afc6a4c5dac5afc5b5c5ffc5c9c6a4c5ffc6bcc599c5dac5c9c599c573c5dac6a4c599c698c6a4c5ffc6bcc599c599c6bcc5ffc6a4c698c599c6a4c5dac6a4c5dac698c599c5dac5c9c599c573c698c599c6a4c5dac599c573c5dac5c9c5c9c5dac573c599c5dac6a4c599c698c573c599c5c9c5dac599c698c5dac6a4c5dac6a4c599c698c6a4c5ffc6bcc599c599c6bcc5ffc6a4c698c599c6a4c5dac573c599c5c9c5dac599c6bcc5ffc6a4c5c9c5ffc5b5c5afc5dac6a4c5afc671c599c698c5dac6a4c698c599c6a4c5dac5dac6a4c5afc671c6a4c5dac671c5afc5ffc6a4c599c6bcc6a4c5dac698c599c599c698c5dac6a4c6bcc599c6a4c5ffc6a4c5dac698c599c5dac5c9c599c573c698c599c6a4c5dac599c573c5dac5c9c599c698c5dac6a4c698c599c6a4c5dac5dac6a4c5afc671c6a4c5dac671c5afc6bcc599c6a4c5ffc599c573c5dac5c9c6a4c5dac671c5afc5ffc5c9c5afc5b5

def lane (A B C D j : ℤ) : ℕ :=
  (A%8).toNat/2+4*((B%8).toNat/2+4*((C%8).toNat/2+4*((D%8).toNat/2+4*(j%4).toNat)))

def value (A B C D j : ℤ) : ℕ := (packed >>> (16*lane A B C D j)) % 65536

def top : ℕ := 1709000051
def bot : ℕ := 1000000000

def chargeBit (A B C D j : ℤ) (e f g h : ℕ) : ℕ :=
  if ((e:ℤ)+f+g+h)%2 = j%2 then
    top^(e+f+g+h)*bot^(4-(e+f+g+h)) *
      value (cf A e) (cf B f) (cf C g) (cf D h) (shift A B C D j e f g h/2)
  else 0

def atZeroOne (f : ℕ → ℕ) : ℕ := f 0 + f 1

def chargeRow (A B C D j : ℤ) : ℕ :=
  atZeroOne fun e => atZeroOne fun f => atZeroOne fun g => atZeroOne fun h =>
    chargeBit A B C D j e f g h

def checkRow (A B C D j : ℤ) : Bool :=
  decide (50000 ≤ value A B C D j) &&
    decide (10000 * chargeRow A B C D j ≤ 5005 * (top+bot)^4 * value A B C D j)

def all (n : ℕ) (f : ℤ → Bool) : Bool :=
  Nat.rec true (fun i b => b && f i) n

def trials : Bool :=
  all 4 fun A => all 4 fun B => all 4 fun C => all 4 fun D => all 8 fun j =>
    checkRow (2*A+1) (2*B+1) (2*C+1) (2*D+1) j

set_option maxHeartbeats 4000000 in
theorem checked : trials = true := by decide +kernel

end Collatz.Barrier.Four.Sharp
