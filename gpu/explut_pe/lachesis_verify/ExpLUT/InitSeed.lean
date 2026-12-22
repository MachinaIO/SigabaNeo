import ExpLUT.InitMachine

/-! Symbolic initialization from the concrete prologue. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify

open Tag in
def seeds (c : Context) : List Tag :=
  let i := c.i
  let a := c.a
  let k := 256*a.L
  let t := [num 32,num (i/32),num (i%32),num i,num (decide (a.n ≤ i)).toNat]
  let base := [num 32,num (i/32),num (i%32),num 786432]
  let cvt := [num 786432,num 1,num 786432,num 17592186830848,num a.n]
  let packet := [ptr .fourth 0,ptr .third 0,ptr .pk 0,ptr .cfg 0]
  let p := [ptr .cfg 0,ptr .pk 0,ptr .third 0]
  match a.task with
  | .setup => base ++ cvt ++ packet ++ [num (786432+k),num (786432+3*k),num (786432+4*k)] ++
    (if a.wide then [ptr .cfg 0,ptr .pk 0] else p) ++ [ptr .fourth 0] ++ t
  | .companion => base ++ [num a.n] ++ packet ++ List.replicate 4 (num (786432+k)) ++
      [num (786432+2*k)] ++ (List.range 5).map (fun j => num (786560+(j+2)*k)) ++ p ++ t
  | .enc => base ++ [num c.x.toNat,num c.y.toNat,num c.msg.toNat,num 0,num 0,num 0,num a.n] ++
    packet ++ [num (786432+k)] ++ p ++ [ptr .fourth 0] ++ t
  | .key => base ++ cvt ++ [ptr .third 0,ptr .pk 0,ptr .cfg 0,num (786432+k),
      num (17592186830976+3*k),num (786560+3*k)] ++ p ++
    if a.wide then [num 32,num (i/32),num (i/32*32),num (i%32),num i,num (decide (a.n ≤ i)).toNat]
    else t

def fill (r : Tags) (d : Nat) : List Tag → Tags
  | [] => r
  | x::xs => fill (r.setIfInBounds d (some x)) (d+1) xs

def start (c : Context) : State :=
  ⟨c.a.prologue.length+1,fill (Array.replicate 25000 none) 0 (seeds c),
    Array.replicate (c.a.bytes/8) false⟩

def checkLane (c : Context) (cs : Body) (fuel : Nat) := inspect c cs fuel (start c) 0

theorem seed_fill {p : Args} {r : Tags} {f : RF} {ts vs} (init : Regs p r f)
    (rel : List.Forall₂ (Holds p) ts vs) (d : Nat) :
    Regs p (fill r d ts) (stamp f d vs) := by
  induction rel generalizing r f d with
  | nil => exact init
  | cons h _ ih => exact ih (set init h) _

theorem seed_ok {p : Args} {c : Context} (r : RF) (hp : p.fits)
    (flags : c.a.task = .enc → (c.x,c.y,c.msg) = (p.x,p.y,p.msg)) :
    Regs p (start c).r (c.a.after p c.i r) := by
  have init : Regs p (Array.replicate 25000 none) r := by
    intro d t h
    simp [get,Array.getElem?_replicate] at h
    split at h <;> contradiction
  obtain ⟨⟨a,b⟩,i,x,y,msg,k⟩ := c
  obtain ⟨cfg,pk,third,fourth⟩ := hp
  cases a <;> cases b <;>
    apply seed_fill init <;>
    repeat' first | apply List.Forall₂.cons | apply List.Forall₂.nil
  all_goals simp [Holds,Bank.base,Nat.mod_eq_of_lt cfg,Nat.mod_eq_of_lt pk,
    Nat.mod_eq_of_lt third,Nat.mod_eq_of_lt fourth] at flags ⊢
  all_goals first | rfl | simp_all

end Verify
end ExpLUT.InitPTX
