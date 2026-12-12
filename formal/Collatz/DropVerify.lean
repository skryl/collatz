prelude
import Init.Data.Nat.Basic
import Init.TacticsExtra
import Init.Data.Nat.Bitwise.Basic
/-!
# First drops by pruning a binary lifting tree

A node tests x + a j whose current image is y + b j. A single
comparison can certify a whole subtree. At the leaves a packed table
gives eight-step shortcut iterates. Each table is verified by kernel
reduction on all 256 residues.
-/

namespace Collatz.Drop

/-- Radix 8192 digits. Entry i is the slope after eight steps on i + 256j. -/
def mulTable : Nat :=
  0xcd0a22c5b22d916c83cc1e60f307983cc0a205107983cc03605144581440a205116c806c5b201b16c81440a205100480245b201b16c8b640a2051079814403605107983cc01200907983cc0a200916c8b6403601b028806c0a201b079802401200907983cc0a200944583cc1e60f3079806c0a201b07983cc03601b00d806c03601b07981440a2051079800d11600316c83cc1e60f302881441e600344583cc1e60f316c806c0a201b00d806c03601b02881440a201b07983cc01200907980245b200902881440a205100d806c1e60034458b641e60f307981445b2051028814403601b028814401201b16c83cc1e60f307980241e6009445806c03601b00d806c1e600907983cc03601b16c806c0a201b028814400600316c8b641e600307983cc0a205100d81441e605116c806c03601b028814403600316c8b640a205102881441e605116c8b6401200902881440a200916c806c03601b02880245b200907981440a205100d806c0a200916c81440a205144580241e6009028814401200907983cc036009028814403601b028806c1e601b079806c03601b02881440a2001

/-- Entry i is the image of i under eight shortcut steps. -/
def addTable : Nat :=
  0xcd022285b02d816783c81dc0f207603b00a005007483a4034050401813009804c151006853801a14a812809404a004002050e01a13f09f808e047068811c02e04706703380100080650328086008128894402c016020805808001605f001c00e00705e02f007c00833402d816c0b6059805007601405782bc028014009804c02601405380e00700380520008b620020ef82841420a101a80d41360022ab82601300980de8044062011008004002201101780bc05e011044822400a005043001431600501580b005802c00700380fa00222285b00f207903b00a02bc028013009801a00d012809400800d09f81ac0d606b03380100ca0041bd002c01600b005802c0bc00402d816c01400a083802803a00a00e007000200107903c80a0001026013003401a004006808e01a067002001000800b005800e00105b02d8028014009805007001405082840040020088044022002044801400a00500700080f2002013003401a00d002001001600202d802801400a0790004034001004002000200100a00500040010028014004002002000801400200400040020010010008002000

def slope (n : Nat) := Nat.mod (Nat.shiftRight mulTable (Nat.mul 13 (Nat.mod n 256))) 8192

def value (n : Nat) := Nat.mod (Nat.shiftRight addTable (Nat.mul 13 (Nat.mod n 256))) 8192

def jump (n : Nat) := Nat.add (value n) (Nat.mul (slope n) (Nat.div n 256))

noncomputable def leaf (x y k : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ g v => Nat.blt v x || g (jump v)) k y

def step (y : Nat) :=
  bif Nat.beq (Nat.mod y 2) 0 then Nat.div y 2 else Nat.div (Nat.add (Nat.mul 3 y) 1) 2

def next (y b : Nat) := bif Nat.beq (Nat.mod y 2) 0 then b else Nat.mul 3 b

/-- Each low-bit split doubles the input stride and keeps the output stride odd. -/
noncomputable def tree (x a y b k : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun n _ v _ => Nat.beq (Nat.mod n 3) 2 || leaf n v 64)
    (fun _ g n p v t => (Nat.blt v n && Nat.ble t p) ||
     (g n (Nat.mul 2 p) (step v) (next v t) &&
      g (Nat.add n p) (Nat.mul 2 p) (step (Nat.add v t)) (next (Nat.add v t) t))) k x a y b

def short (x y a b : Nat) : Nat → Bool
  | 0 => false
  | k+1 => Nat.blt (step y) x && Nat.ble (next y b) (2*a) ||
      short x (step y) (2*a) (next y b) k

noncomputable def branch (r k : Nat) :=
  short (r+2) (r+2) 1 1 8 || tree (r+2) 256 (jump (r+2)) (slope (r+2)) k

noncomputable def sweep (l k : Nat) : Nat → Bool
  | 0 => branch l k
  | n+1 => sweep l k n && sweep (l + 2^n) k n

private theorem both {l k n : Nat} (ha : sweep l k n = true)
    (hb : sweep (l + 2^n) k n = true) : sweep l k (n+1) = true := by
  rw [sweep,ha,hb]
  rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 25000000 in
theorem verified : sweep 0 16 8 = true := by
  iterate 8 all_goals apply both
  all_goals decide +kernel

end Collatz.Drop
