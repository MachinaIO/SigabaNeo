import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideSite

/-!
# Shift the division window and advance the counter
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace Site

variable (s : Site) (w : Window) (q c r : UInt64)

def afterShift (s : Site) (w : Window) (q : UInt64)
    (t : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) : SymRegs :=
  (s.pick 298 519 924,t.2.2.2.2) :: s.shifted w q t.1 t.2.1 t.2.2.1 t.2.2.2.1

theorem zeroProduct : Segment s.code s.uses (s.next true) s.shift
    (s.remRegs w q c r 0) (s.zeros w q c r (products q 0)) := by
  cases s <;> exact ⟨rfl,by live,rfl⟩

def halfway (s : Site) := s.pick 366 682 1202

def moved (s : Site) (w : Window) (q r f e c cc : UInt64) : SymRegs :=
  (s.pick 108 108 148,cc) :: (s.pick 219 440 845,r) :: (s.pick 223 444 849,0) ::
    (s.pick 256 477 882,0) :: (s.pick 277 498 903,f) :: (s.qreg,q) ::
    (s.pick 78 326 710,c) :: (s.pick 77 325 709,e) :: s.fixed w w.d

theorem shiftLow :
    let x := subtractWord w.f 0
    let y := subtractNext w.e 0 x.2
    let z := subtractNext c 0 y.2
    Segment s.code s.uses s.shift s.halfway (s.zeros w q c r (0,0,0))
      (s.moved w q r x.1 y.1 z.1 z.2) := by
  cases s <;> exact ⟨rfl,by live,rfl⟩

def tested (s : Site) (w : Window) (q f e c r z : UInt64) : SymRegs :=
  (s.pick 294 515 920,z) :: s.shifted w q f e c r

theorem shiftHigh (f e cc : UInt64) :
    let x := subtractNext r 0 cc
    let y := subtractNext 0 0 x.2
    let z := subtractNext 0 0 y.2
    Segment s.code s.uses s.halfway (s.skip-1) (s.moved w q r f e c cc)
      (s.tested w q f e c x.1 z.1) := by
  cases s <;> exact ⟨rfl,by live,rfl⟩

theorem shiftTest (f e z : UInt64) :
    Segment s.code s.uses (s.skip-1) s.skip (s.tested w q f e c r z)
      (s.afterShift w q (f,e,c,r,if z.toNat % 2^32 = 4294967295 then 0 else 1)) := by
  cases s <;> exact ⟨rfl,by live,rfl⟩

theorem shiftDigit {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {z : Thread} {ρ : SymRegs} (code : (P.env t).code = s.code) (win : (P.env t).window = 0)
    (keep : ∀ r ∈ ρ, s.uses r.1 = false)
    (h : Abs z s.shift (s.zeros w q c r (0,0,0) ++ ρ)) :
    ∃ y, Lane P t R M N z y blank ∧
      Abs y s.skip (s.afterShift w q (shiftWords w.f w.e c r) ++ ρ) := by
  obtain ⟨m,l,hm⟩ := (s.shiftLow w q c r).run (R := R) (M := M) (N := N) code win keep h
  obtain ⟨y,ly,hy⟩ := (s.shiftHigh w q _ r _ _ _).run (R := R) (M := M) (N := N)
    code win keep hm
  obtain ⟨y',l',hy'⟩ := (s.shiftTest w q _ _ _ _ _).run
    (R := R) (M := M) (N := N) code win keep hy
  exact ⟨y',l.before (ly.before l'),hy'⟩

theorem skipBranch : s.code[s.skip]? = some (some (s.pick 298 519 924,true),.bra s.tail) := by
  cases s <;> rfl

def tick (w : Window) := low32 (w.pos + 32)

def again (s : Site) (w : Window) : UInt64 :=
  match s with
  | .matrix => if (tick w).toNat % 2^32 ≤ 97 then 1 else 0
  | _ => if (tick w).toNat % 2^32 < 98 then 1 else 0

def advance (w : Window) (q : UInt64) : Window := ⟨w.d,w.k,tick w,q,w.f,0⟩

def returning (s : Site) (w : Window) (q c r : UInt64) (last : Bool) :=
  (s.pick 311 532 937,s.again w) ::
    (if last then s.leave w q c r else s.initial (advance w q) r c w.e)

theorem tickCount (last : Bool) : Segment s.code s.uses s.tail s.finish
    (s.afterShift w q (w.f,w.e,c,r,1)) (s.returning w q c r last) := by
  cases s <;> cases last <;> exact ⟨rfl,by live,rfl⟩

theorem backBranch :
    s.code[s.finish]? = some (some (s.pick 311 532 937,true),.bra s.start) := by
  cases s <;> rfl

end Site

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
