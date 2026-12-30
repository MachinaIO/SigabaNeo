import SigabaNeoStd.GPU.PTX.Block.Division
import SigabaNeoStd.Lattices.GPU.Run.Switching.Strips

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! All sixteen residue sites share a fast path, a u32 path and a u64
path. Some sites recompute the absolute value instead of keeping it
live across a branch. The cuts below follow the actual register
allocation and instruction boundaries in the two modules. -/

namespace Lift

structure Site where
  start : ℕ
  test : ℕ
  src : ℕ
  row : ℕ
  slot : ℕ
  again : Bool

def site (m : Mode) (r : ℕ) : Site :=
  match m with
  | .up _ =>
    match r with
    | 0 => ⟨1931,1946,1789,1780,1820,false⟩
    | 1 => ⟨1979,1991,1829,1822,1858,false⟩
    | 2 => ⟨2023,2035,1867,1860,1896,false⟩
    | 3 => ⟨2067,2079,1905,1898,1934,false⟩
    | 4 => ⟨2111,2123,1943,1936,1979,true⟩
    | 5 => ⟨2162,2174,1988,1981,2025,true⟩
    | 6 => ⟨2214,2226,2034,2027,2073,true⟩
    | _ => ⟨2268,2280,2082,2075,2137,true⟩
  | .down _ =>
    match r with
    | 0 => ⟨1938,1953,1796,1787,1827,false⟩
    | 1 => ⟨1986,1998,1836,1829,1866,false⟩
    | 2 => ⟨2031,2043,1875,1868,1912,true⟩
    | 3 => ⟨2083,2095,1921,1914,1958,true⟩
    | 4 => ⟨2135,2147,1967,1960,2008,true⟩
    | 5 => ⟨2191,2203,2017,2010,2059,true⟩
    | 6 => ⟨2248,2260,2068,2061,2109,true⟩
    | _ => ⟨2304,2316,2118,2111,2172,true⟩

def denom : Mode → ℕ
  | .up _ => 1792 | .down _ => 1799

namespace Site
variable (s : Site)

def pos := s.src-4
def dest := s.src+1
def flag := s.src + if s.src = 1789 ∨ s.src = 1796 then 4 else 3
def extra := if s.again then 2 else 0
def checkSize := 3 + s.extra
def selectPC := s.test+1+s.checkSize
def widePC := s.selectPC+1+s.extra
def smallPC := s.widePC+2
def narrowPC := s.smallPC+(s.extra+2)
def donePC := s.narrowPC+2
def fits := s.flag+s.checkSize
def wideNum := if s.again then s.flag+6 else s.dest
def narrowDen := s.flag + if s.again then 10 else 4
def narrowNum := s.narrowDen+1
def narrowOut := s.narrowDen+2

end Site

def before (m : Mode) (r : ℕ) :=
  if r < 8 then (site m r).start else match m with
    | .up _ => 2339
    | .down _ => 2374

def bit (p : Prop) [Decidable p] : UInt64 := if p then 1 else 0

def mag (v : UInt64) :=
  if toInt 64 v.toNat < toInt 64 (0-v).toNat then 0-v else v

def smallTest (v q : UInt64) :=
  bit (((mag v ||| q) &&& 18446744069414584320) = 0)

def magSign (v : UInt64) := bit (toInt 64 v.toNat < toInt 64 (0:UInt64).toNat)

def lifted (v q : UInt64) :=
  let z := mag v % q
  let nz : UInt64 := if z = 0 then 0 else 1
  if ((magSign v &&& nz) &&& 1) = 0 then z else q-z

theorem mag_eq (v : UInt64) : mag v = magnitude v := by
  have hv : v.toNat < 2^64 := v.toNat_lt
  have hn : (0-v).toNat < 2^64 := (0-v).toNat_lt
  unfold mag magnitude negative
  simp only [toInt,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hn]
  rw [UInt64.toNat_sub,UInt64.toNat_zero]
  split_ifs <;> first | rfl | (apply UInt64.toNat_inj.mp; simp only [UInt64.toNat_sub,UInt64.toNat_zero]; omega)

theorem magSign_eq (v : UInt64) : magSign v = bit (negative v) := by
  unfold magSign bit negative
  simp only [toInt,UInt64.toNat_zero,Nat.zero_mod,Nat.mod_eq_of_lt v.toNat_lt]
  split_ifs <;> first | rfl | have := v.toNat_lt;omega

theorem lifted_eq (v q : UInt64) : lifted v q = lift q v := by
  unfold lifted lift
  rw [mag_eq,magSign_eq]
  by_cases h : negative v <;> by_cases z : magnitude v % q = 0 <;>
    simp only [bit,h,z,↓reduceIte,ne_eq,not_true_eq_false,not_false_eq_true,and_true,
      and_false] <;> rfl

variable {m : Mode} {p : Param m}

def bias (p : Param m) (t : GridId p) := wide (u (p.row t.1)) 8192

def startRegs {m : Mode} (p : Param m) (L : Layout m) (t : GridId p) : SymRegs :=
  let mask := match m with | .up _ => 1772 | .down _ => 1780
  (8,u L.scratchAddr)::(tidReg m,u t.2)::(mask,low32 (u t.1 &&& 3))::pairRegs p L t

def field : Mode → ℕ
  | .up _ => 1783 | .down _ => 1790

def coords (p : Param m) (t : GridId p) : SymRegs :=
  let f := field m
  [(f,Column.col t.1 t.2),(f-1,Column.lo t.2),(f-4,bias p t)]

def extras {m : Mode} (p : Param m) (L : Layout m) (t : GridId p) (r : ℕ) : SymRegs :=
  let tid := u t.2
  let ptr := u L.scratchAddr
  match m with
  | .up _ => match r with
    | 1 | 2 | 3 => [(1819,1024)]
    | 6 => [(2004,tid)]
    | 7 => [(2051,tid),(2053,ptr)]
    | _ => []
  | .down _ => match r with
    | 1 => [(1826,1024)]
    | 2 => [(1846,tid)]
    | 3 => [(1892,tid)]
    | 4 => [(1938,tid)]
    | 5 => [(1988,tid),(1986,ptr)]
    | 6 => [(2039,tid),(2037,ptr),(2033,bias p t)]
    | 7 => [(2084,tid),(2089,ptr),(2086,bias p t)]
    | _ => []

def pos (t : GridId p) (r : ℕ) := u (Tile.column.pos t.1 (pid t.2 r))
def shared (t : GridId p) (r : ℕ) := Column.shared t.2 r

def older (p : Param m) (L : Layout m) (t : GridId p) (r : ℕ) :=
  extras p L t r ++ ((List.range r).flatMap fun k =>
    [((site m k).pos,pos t k),((site m k).slot,shared t k)]) ++ startRegs p L t

def currentRegs (p : Param m) (L : Layout m) (t : GridId p) (r : ℕ) :=
  if r = 0 then startRegs p L t else
    (denom m,p.q (p.col t.1))::(coords p t ++ older p L t r)

def frame (p : Param m) (L : Layout m) (t : GridId p) (r : ℕ) : SymRegs :=
  let s := site m r
  (s.pos,pos t r)::(s.row,Column.row t.2 r)::(coords p t ++ older p L t r)

def operands (s : Site) (den : ℕ) (v q : UInt64) (ρ : SymRegs) : SymRegs :=
  (s.src,v)::(den,q)::ρ

def words (s : Site) (den : ℕ) (v q z : UInt64) (ρ : SymRegs) : SymRegs :=
  (s.dest,z)::operands s den v q ρ

def beginRem (s : Site) (den : ℕ) (v q : UInt64) (ρ : SymRegs) : SymRegs :=
  (s.flag,bit ((mag v).toNat < q.toNat))::words s den v q (mag v) ρ

def chooseRem (s : Site) (den : ℕ) (v q : UInt64) (ρ : SymRegs) : SymRegs :=
  (s.fits,smallTest v q)::words s den v q (mag v) ρ

def bigRem (s : Site) (den : ℕ) (v q : UInt64) (ρ : SymRegs) : SymRegs :=
  (s.wideNum,mag v)::operands s den v q ρ

def narrowRem (s : Site) (den : ℕ) (v q : UInt64) (ρ : SymRegs) : SymRegs :=
  (s.narrowNum,low32 (mag v))::(s.narrowDen,low32 q)::operands s den v q ρ

end Lift

end SigabaNeo.Lattices.GPU.Switching
